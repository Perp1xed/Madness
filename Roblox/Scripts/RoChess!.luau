-- Beta - Script

local ReplicatedStorage = game:GetService("ReplicatedStorage")

local shared = ReplicatedStorage:WaitForChild("Chess")
local client = ReplicatedStorage:WaitForChild("ChessClient")

local App = require(client:WaitForChild("App"))
local Config = require(shared:WaitForChild("Config"))
local Catalog = require(shared:WaitForChild("Cosmetics"))
local Rules = require(shared:WaitForChild("Engine"))
local Variants = require(shared:WaitForChild("Variants"))
local Rayfield = loadstring(game:HttpGet("https://sirius.menu/gen2"))()

local function e(slice: number, elapsed: number): number
	return if slice + elapsed > 1 / 56
		then math.max(0.005, slice * 0.8)
		else math.min(0.008, slice * 1.1)
end

local function f(text: string)
	local digits = table.create(122, 0)
	for i = 1, 64 do
		local symbol =
			string.byte("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/", i)
		digits[symbol] = i - 1
	end
	local bytes = buffer.create(#text // 4 * 3 + 1)
	for i = 0, #text // 4 - 1 do
		local a, b, c, d = string.byte(text, i * 4 + 1, i * 4 + 4)
		local group = digits[a] * 262144 + digits[b] * 4096 + digits[c] * 64 + digits[d]
		buffer.writeu32(bytes, i * 3, bit32.byteswap(group * 256))
	end

	local offset = 0
	local function m(): number
		offset += 1
		return buffer.readi8(bytes, offset - 1) / 100
	end
	local function o(): number
		offset += 2
		return buffer.readi16(bytes, offset - 2) / 16384
	end
	local function s(read: () -> number, count: number): { vector }
		local row = table.create(count, vector.zero)
		for i = 1, count do
			row[i] = vector.create(read(), read(), read())
		end
		return row
	end

	local weights, outputs, outputBias = {}, {}, {}
	for i = 1, 768 do
		weights[i] = s(m, 32)
	end
	local featureBias = s(o, 32)
	for i = 1, 8 do
		outputs[i] = s(o, 64)
	end
	for i = 1, 8 do
		outputBias[i] = o()
	end
	return weights, outputs, outputBias, featureBias
end

local function g(
	weights: { { vector } },
	outputs: { { vector } },
	outputBias: { number },
	featureBias: { vector }
)
	local band = bit32.band
	local extract = bit32.extract
	local abs, floor, max, min = math.abs, math.floor, math.max, math.min
	local dot, clamp = vector.dot, vector.clamp
	local clock = os.clock

	local offBoard = 0 / 0
	local mate, infinity, mateBound = 30000, 32000, 29000
	local width = #featureBias
	local zero, one = vector.zero, vector.one
	local tableSize = 2 ^ 18

	local knightSteps = { -21, -19, -12, -8, 8, 12, 19, 21 }
	local kingSteps = { -11, -9, 9, 11, -10, -1, 1, 10 }
	local seeValues = { 100, 320, 330, 500, 950, 20000 }
	local pieceIds = { p = 1, n = 2, b = 3, r = 4, q = 5, k = 6 }
	local promotionNames = { "", "n", "b", "r", "q" }

	local squares, square64 = table.create(64, 0), table.create(120, 0)
	local names = table.create(120, "")
	local castlingMask = table.create(120, 15)
	for i = 0, 63 do
		local square = 22 + i % 8 + i // 8 * 10
		squares[i + 1] = square
		square64[square] = i
		names[square] = string.char(97 + i % 8, 49 + i // 8)
	end
	castlingMask[22], castlingMask[26], castlingMask[29] = 13, 12, 14
	castlingMask[92], castlingMask[96], castlingMask[99] = 7, 3, 11

	local isAligned = table.create(16384, false)
	for _, from in squares do
		for _, step in kingSteps do
			local to = from + step
			while square64[to] ~= 0 or to == 22 do
				isAligned[from + to * 128] = true
				to += step
			end
		end
	end

	local random = Random.new()
	local function m(): number
		return random:NextInteger(1, 2 ^ 46)
	end

	local pieceKeys, whiteRows, blackRows = {}, {}, {}
	for piece = -6, 6 do
		local keysOfPiece = table.create(120, 0)
		local rowsForWhite, rowsForBlack =
			table.create(120, featureBias), table.create(120, featureBias)
		if piece ~= 0 then
			for i = 0, 63 do
				local square = squares[i + 1]
				local mirrored = bit32.bxor(i, 56)
				local own, other = (abs(piece) - 1) * 64, (abs(piece) + 5) * 64
				keysOfPiece[square] = m()
				rowsForWhite[square] = weights[(if piece > 0 then own else other) + i + 1]
				rowsForBlack[square] = weights[(if piece > 0 then other else own) + mirrored + 1]
			end
		end
		pieceKeys[piece + 7], whiteRows[piece + 7], blackRows[piece + 7] =
			keysOfPiece, rowsForWhite, rowsForBlack
	end
	local blackKey = m()
	local castlingKeys, enPassantKeys = table.create(16, 0), table.create(120, 0)
	for i = 2, 16 do
		castlingKeys[i] = m()
	end
	for _, square in squares do
		enPassantKeys[square] = m()
	end

	local board = table.create(120, offBoard)
	local kings = { 0, 0, 0 }
	local side, castling, enPassant, halfmoves, pieceCount, key, ply = 1, 0, 0, 0, 0, 0, 0

	local keys, playedMoves, movedPieces, capturedPieces = {}, {}, {}, {}
	local oldCastling, oldEnPassant, oldHalfmoves = {}, {}, {}
	local isFresh, whiteSums, blackSums = {}, {}, {}
	local moveLists, scoreLists, quietLists = {}, {}, {}
	local killers, staticEvals = table.create(256, 0), table.create(256, 0)
	for i = 0, 255 do
		whiteSums[i], blackSums[i] = table.create(width, zero), table.create(width, zero)
		moveLists[i], scoreLists[i], quietLists[i] =
			table.create(128, 0), table.create(128, 0), table.create(128, 0)
		keys[i], playedMoves[i], movedPieces[i], capturedPieces[i] = 0, 0, 0, 0
		oldCastling[i], oldEnPassant[i], oldHalfmoves[i], isFresh[i] = 0, 0, 0, false
	end

	local tableKeys, tableMoves = table.create(tableSize, 0), table.create(tableSize, 0)
	local tableData, tableEvals = table.create(tableSize, 0), table.create(tableSize, 0)
	local history = table.create(32768, 0)
	local followups = table.create(768 * 768, 0)

	local corrections = table.create(32768, 0)
	local pawnKey, oldPawnKeys = 0, table.create(256, 0)

	local reductions = table.create(64 * 64, 0)
	for depth = 1, 63 do
		for count = 1, 63 do
			reductions[depth * 64 + count] = floor(0.4 + math.log(depth) * math.log(count) / 2.6)
		end
	end

	local nodes, isStopped, deadline, sliceEnd, slice = 0, false, 0, 0, 0
	local isCancelled: (() -> boolean)?
	local rootPly, rootMove, rootScore = 0, 0, 0

	local function o(move: number)
		local from, to = band(move, 127), extract(move, 7, 7)
		local promotion, flag = extract(move, 14, 3), extract(move, 17, 3)
		local piece, captured = board[from], board[to]
		local victimSquare = to

		ply += 1
		keys[ply], playedMoves[ply], movedPieces[ply] = key, move, piece
		oldCastling[ply], oldEnPassant[ply], oldHalfmoves[ply] = castling, enPassant, halfmoves
		isFresh[ply] = false

		if flag == 2 then
			victimSquare = to - 10 * side
			captured = -side
			board[victimSquare] = 0
		end
		capturedPieces[ply] = captured
		oldPawnKeys[ply] = pawnKey

		local placed = if promotion ~= 0 then promotion * side else piece
		board[from], board[to] = 0, placed
		local nextKey = key
			+ blackKey * side
			- pieceKeys[piece + 7][from]
			+ pieceKeys[placed + 7][to]

		if captured ~= 0 then
			nextKey -= pieceKeys[captured + 7][victimSquare]
			if captured == -side then
				pawnKey -= pieceKeys[captured + 7][victimSquare]
			end
			pieceCount -= 1
			halfmoves = 0
		elseif piece == side then
			halfmoves = 0
		else
			halfmoves += 1
		end

		if piece == side then
			pawnKey -= pieceKeys[piece + 7][from]
			if promotion == 0 then
				pawnKey += pieceKeys[piece + 7][to]
			end
		end

		if enPassant ~= 0 then
			nextKey -= enPassantKeys[enPassant]
			enPassant = 0
		end

		if piece == 6 * side then
			kings[side + 2] = to
			if flag >= 3 then
				local rookFrom, rookTo = to + 1, to - 1
				if flag == 4 then
					rookFrom, rookTo = to - 2, to + 1
				end
				local rook = 4 * side
				board[rookFrom], board[rookTo] = 0, rook
				nextKey += pieceKeys[rook + 7][rookTo] - pieceKeys[rook + 7][rookFrom]
			end
		elseif flag == 1 and (board[to - 1] == -side or board[to + 1] == -side) then
			enPassant = from + 10 * side
			nextKey += enPassantKeys[enPassant]
		end

		if castling ~= 0 then
			local rights = band(castling, castlingMask[from], castlingMask[to])
			if rights ~= castling then
				nextKey += castlingKeys[rights + 1] - castlingKeys[castling + 1]
				castling = rights
			end
		end

		key = nextKey
		side = -side
	end

	local function s()
		side = -side
		local move, piece, captured = playedMoves[ply], movedPieces[ply], capturedPieces[ply]
		local from, to, flag = band(move, 127), extract(move, 7, 7), extract(move, 17, 3)
		key, castling, enPassant, halfmoves =
			keys[ply], oldCastling[ply], oldEnPassant[ply], oldHalfmoves[ply]
		pawnKey = oldPawnKeys[ply]
		ply -= 1

		board[from] = piece
		if flag == 2 then
			board[to] = 0
			board[to - 10 * side] = captured
		else
			board[to] = captured
		end
		if captured ~= 0 then
			pieceCount += 1
		end
		if piece == 6 * side then
			kings[side + 2] = from
			if flag == 3 then
				board[to + 1], board[to - 1] = 4 * side, 0
			elseif flag == 4 then
				board[to - 2], board[to + 1] = 4 * side, 0
			end
		end
	end

	local function t()
		ply += 1
		keys[ply], playedMoves[ply], movedPieces[ply], capturedPieces[ply] = key, 0, 0, 0
		oldCastling[ply], oldEnPassant[ply], oldHalfmoves[ply] = castling, enPassant, halfmoves
		isFresh[ply] = false
		key += blackKey * side
		if enPassant ~= 0 then
			key -= enPassantKeys[enPassant]
			enPassant = 0
		end
		halfmoves += 1
		side = -side
	end

	local function u()
		side = -side
		key, enPassant, halfmoves = keys[ply], oldEnPassant[ply], oldHalfmoves[ply]
		ply -= 1
	end

	local function v(square: number, by: number): boolean
		local pawnRow = square - 10 * by
		if board[pawnRow - 1] == by or board[pawnRow + 1] == by then
			return true
		end

		local knight = 2 * by
		if
			board[square - 21] == knight
			or board[square - 19] == knight
			or board[square - 12] == knight
			or board[square - 8] == knight
			or board[square + 8] == knight
			or board[square + 12] == knight
			or board[square + 19] == knight
			or board[square + 21] == knight
		then
			return true
		end

		local king, queen = 6 * by, 5 * by
		local slider = 3 * by
		for i = 1, 8 do
			if i == 5 then
				slider = 4 * by
			end
			local step = kingSteps[i]
			local target = square + step
			local piece = board[target]
			if piece == 0 then
				repeat
					target += step
					piece = board[target]
				until piece ~= 0
			elseif piece == king then
				return true
			end
			if piece == slider or piece == queen then
				return true
			end
		end
		return false
	end

	local function w(square: number, by: number): number
		local pawnRow = square - 10 * by
		if board[pawnRow - 1] == by then
			return pawnRow - 1
		elseif board[pawnRow + 1] == by then
			return pawnRow + 1
		end

		local knight = 2 * by
		for i = 1, 8 do
			local from = square + knightSteps[i]
			if board[from] == knight then
				return from
			end
		end

		local king, queen = 6 * by, 5 * by
		local slider = 3 * by
		local rookFrom, queenFrom, kingFrom = 0, 0, 0
		for i = 1, 8 do
			if i == 5 then
				slider = 4 * by
			end
			local step = kingSteps[i]
			local from = square + step
			local piece = board[from]
			if piece == king then
				kingFrom = from
			else
				while piece == 0 do
					from += step
					piece = board[from]
				end
				if piece == slider then
					if i < 5 then
						return from
					end
					rookFrom = from
				elseif piece == queen then
					queenFrom = from
				end
			end
		end
		return if rookFrom ~= 0 then rookFrom elseif queenFrom ~= 0 then queenFrom else kingFrom
	end

	local liftedSquares, liftedPieces = table.create(32, 0), table.create(32, 0)

	local function x(move: number, threshold: number): boolean
		local from, to = band(move, 127), extract(move, 7, 7)
		local piece, captured = abs(board[from]), abs(board[to])
		local balance = (if captured ~= 0 then seeValues[captured] else 0) - threshold
		if balance < 0 then
			return false
		end
		balance -= seeValues[piece]
		if balance >= 0 then
			return true
		end

		local count = 1
		liftedSquares[1], liftedPieces[1] = from, board[from]
		board[from] = 0
		local mover = -side
		while true do
			local attacker = w(to, mover)
			if attacker == 0 then
				break
			end
			local value = abs(board[attacker])
			if value == 6 then
				local lifted = board[attacker]
				board[attacker] = 0
				local isDefended = w(to, -mover) ~= 0
				board[attacker] = lifted
				if isDefended then
					break
				end
			end
			count += 1
			liftedSquares[count], liftedPieces[count] = attacker, board[attacker]
			board[attacker] = 0
			mover = -mover
			balance = -balance - 1 - seeValues[value]
			if balance >= 0 then
				break
			end
		end
		for i = 1, count do
			board[liftedSquares[i]] = liftedPieces[i]
		end
		return mover ~= side
	end

	local function y(list: { number }): number
		local count = 0
		local forward = 10 * side
		for i = 1, 64 do
			local from = squares[i]
			local piece = board[from] * side
			if piece > 0 then
				local origin = from
				if piece == 1 then
					local ahead = from + forward
					local isPromoting = if side == 1 then from > 81 else from < 40
					if isPromoting then
						if board[ahead] == 0 then
							list[count + 1] = origin + ahead * 128 + 81920
							list[count + 2] = origin + ahead * 128 + 32768
							count += 2
						end
						for to = ahead - 1, ahead + 1, 2 do
							if board[to] * side < 0 then
								list[count + 1] = origin + to * 128 + 81920
								list[count + 2] = origin + to * 128 + 32768
								count += 2
							end
						end
					else
						local to = ahead - 1
						if board[to] * side < 0 then
							count += 1
							list[count] = origin + to * 128
						elseif to == enPassant then
							count += 1
							list[count] = origin + to * 128 + 262144
						end
						to = ahead + 1
						if board[to] * side < 0 then
							count += 1
							list[count] = origin + to * 128
						elseif to == enPassant then
							count += 1
							list[count] = origin + to * 128 + 262144
						end
					end
				elseif piece == 2 then
					for j = 1, 8 do
						local to = from + knightSteps[j]
						if board[to] * side < 0 then
							count += 1
							list[count] = origin + to * 128
						end
					end
				elseif piece == 6 then
					for j = 1, 8 do
						local to = from + kingSteps[j]
						if board[to] * side < 0 then
							count += 1
							list[count] = origin + to * 128
						end
					end
				else
					for j = if piece == 4 then 5 else 1, if piece == 3 then 4 else 8 do
						local step = kingSteps[j]
						local to = from + step
						local target = board[to]
						while target == 0 do
							to += step
							target = board[to]
						end
						if target * side < 0 then
							count += 1
							list[count] = origin + to * 128
						end
					end
				end
			end
		end
		return count
	end

	local function z(list: { number }, count: number, isInCheck: boolean): number
		local forward = 10 * side
		for i = 1, 64 do
			local from = squares[i]
			local piece = board[from] * side
			if piece > 0 then
				if piece == 1 then
					local to = from + forward
					if board[to] == 0 and (if side == 1 then from < 82 else from > 39) then
						count += 1
						list[count] = from + to * 128
						if
							(if side == 1 then from < 40 else from > 81)
							and board[to + forward] == 0
						then
							count += 1
							list[count] = from + (to + forward) * 128 + 131072
						end
					end
				elseif piece == 2 then
					for j = 1, 8 do
						local to = from + knightSteps[j]
						if board[to] == 0 then
							count += 1
							list[count] = from + to * 128
						end
					end
				elseif piece == 6 then
					for j = 1, 8 do
						local to = from + kingSteps[j]
						if board[to] == 0 then
							count += 1
							list[count] = from + to * 128
						end
					end
				else
					for j = if piece == 4 then 5 else 1, if piece == 3 then 4 else 8 do
						local step = kingSteps[j]
						local to = from + step
						while board[to] == 0 do
							count += 1
							list[count] = from + to * 128
							to += step
						end
					end
				end
			end
		end

		if castling ~= 0 and not isInCheck then
			local king = kings[side + 2]
			local rights = if side == 1 then castling else castling // 4
			if
				band(rights, 1) ~= 0
				and board[king + 1] == 0
				and board[king + 2] == 0
				and not v(king + 1, -side)
			then
				count += 1
				list[count] = king + (king + 2) * 128 + 393216
			end
			if
				band(rights, 2) ~= 0
				and board[king - 1] == 0
				and board[king - 2] == 0
				and board[king - 3] == 0
				and not v(king - 1, -side)
			then
				count += 1
				list[count] = king + (king - 2) * 128 + 524288
			end
		end
		return count
	end

	local function A()
		local white, black = whiteSums[ply], blackSums[ply]
		for i = 1, width do
			white[i], black[i] = featureBias[i], featureBias[i]
		end
		for _, square in squares do
			local piece = board[square]
			if piece ~= 0 then
				local rowWhite, rowBlack =
					whiteRows[piece + 7][square], blackRows[piece + 7][square]
				for i = 1, width do
					white[i] += rowWhite[i]
					black[i] += rowBlack[i]
				end
			end
		end
		isFresh[ply] = true
	end

	local function B(): number
		local first = ply
		while not isFresh[first] do
			first -= 1
		end
		for at = first + 1, ply do
			local move, piece, captured = playedMoves[at], movedPieces[at], capturedPieces[at]
			local whiteFrom, blackFrom = whiteSums[at - 1], blackSums[at - 1]
			local white, black = whiteSums[at], blackSums[at]
			isFresh[at] = true
			if move == 0 then
				table.move(whiteFrom, 1, width, 1, white)
				table.move(blackFrom, 1, width, 1, black)
				continue
			end

			local from, to = band(move, 127), extract(move, 7, 7)
			local promotion, flag = extract(move, 14, 3), extract(move, 17, 3)
			local mover = if piece > 0 then 1 else -1
			local placed = if promotion ~= 0 then promotion * mover else piece
			local whiteOut, blackOut = whiteRows[piece + 7][from], blackRows[piece + 7][from]
			local whiteIn, blackIn = whiteRows[placed + 7][to], blackRows[placed + 7][to]

			if captured ~= 0 then
				local square = if flag == 2 then to - 10 * mover else to
				local whiteLost, blackLost =
					whiteRows[captured + 7][square], blackRows[captured + 7][square]
				for i = 1, width do
					white[i] = whiteFrom[i] + whiteIn[i] - whiteOut[i] - whiteLost[i]
					black[i] = blackFrom[i] + blackIn[i] - blackOut[i] - blackLost[i]
				end
			elseif flag >= 3 then
				local rook = 4 * mover + 7
				local rookFrom, rookTo = to + 1, to - 1
				if flag == 4 then
					rookFrom, rookTo = to - 2, to + 1
				end
				local whiteRookOut, whiteRookIn = whiteRows[rook][rookFrom], whiteRows[rook][rookTo]
				local blackRookOut, blackRookIn = blackRows[rook][rookFrom], blackRows[rook][rookTo]
				for i = 1, width do
					white[i] = whiteFrom[i]
						+ whiteIn[i]
						- whiteOut[i]
						+ whiteRookIn[i]
						- whiteRookOut[i]
					black[i] = blackFrom[i]
						+ blackIn[i]
						- blackOut[i]
						+ blackRookIn[i]
						- blackRookOut[i]
				end
			else
				for i = 1, width do
					white[i] = whiteFrom[i] + whiteIn[i] - whiteOut[i]
					black[i] = blackFrom[i] + blackIn[i] - blackOut[i]
				end
			end
		end

		local own, other = whiteSums[ply], blackSums[ply]
		if side == -1 then
			own, other = other, own
		end
		local bucket = min(8, (pieceCount - 2) // 4 + 1)
		local output = outputs[bucket]
		local sum = outputBias[bucket]
		for i = 1, width do
			local a, b = clamp(own[i], zero, one), clamp(other[i], zero, one)
			sum += dot(a * a, output[i]) + dot(b * b, output[i + width])
		end
		return max(-20000, min(20000, floor(sum * 400)))
	end

	local function C()
		local now = clock()
		if now >= deadline then
			isStopped = true
		elseif now >= sliceEnd then
			slice = e(slice, task.wait())
			sliceEnd = clock() + slice
			if isCancelled and isCancelled() then
				isStopped = true
			end
		end
	end

	local function D(): boolean
		local count = 0
		for at = ply - 1, max(1, ply - halfmoves + 1), -2 do
			if keys[at] == key then
				if at > rootPly then
					return true
				end
				count += 1
				if count == 2 then
					return true
				end
			end
		end
		return false
	end

	local function E(from: number, flag: number, isInCheck: boolean): boolean
		local king = kings[2 - side]
		if
			isInCheck
			or flag == 2
			or king == extract(playedMoves[ply], 7, 7)
			or isAligned[king + from * 128]
		then
			return not v(king, side)
		end
		return true
	end

	local function F(
		depth: number,
		height: number,
		score: number,
		bound: number,
		move: number,
		evaluation: number
	)
		local slot = key % tableSize + 1
		if tableKeys[slot] == key then
			if bound ~= 1 and depth + 3 < tableData[slot] // 4 % 256 then
				return
			end
			if move == 0 then
				move = tableMoves[slot]
			end
		end
		if score > mateBound then
			score += height
		elseif score < -mateBound then
			score -= height
		end
		tableKeys[slot], tableMoves[slot], tableEvals[slot] = key, move, evaluation
		tableData[slot] = (score + 32768) * 1024 + depth * 4 + bound
	end

	local function G(evaluation: number): number
		return evaluation + floor(corrections[pawnKey % 16384 + (if side == 1 then 1 else 16385)])
	end

	local function H(alpha: number, beta: number, height: number): number
		nodes += 1
		if nodes % 32 == 0 then
			C()
		end
		if isStopped then
			return 0
		end

		local slot = key % tableSize + 1
		local hashMove, evaluation = 0, nil
		if tableKeys[slot] == key then
			local data = tableData[slot]
			local bound, score = data % 4, data // 1024 - 32768
			if score > mateBound then
				score -= height
			elseif score < -mateBound then
				score += height
			end
			if bound == 1 or bound == 2 and score >= beta or bound == 3 and score <= alpha then
				return score
			end
			hashMove, evaluation = tableMoves[slot], tableEvals[slot]
		end

		local isInCheck = v(kings[side + 2], -side)
		local best = -infinity
		if not isInCheck then
			evaluation = evaluation or B()
			best = G(evaluation :: number)
			if best >= beta or height >= 120 then
				return best
			end
			alpha = max(alpha, best)
		elseif height >= 120 then
			return 0
		end
		local base = best

		local list, scores = moveLists[ply], scoreLists[ply]
		local count = y(list)
		for i = 1, count do
			local move = list[i]
			local victim = abs(board[extract(move, 7, 7)])
			scores[i] = if move == hashMove
				then 1e6
				else victim * 16 - abs(board[band(move, 127)]) + (if move >= 81920
						and extract(move, 14, 3) == 5
					then 64
					else 0)
		end
		if isInCheck then
			local captures = count
			count = z(list, count, true)
			local offset = if side == 1 then 0 else 16384
			for i = captures + 1, count do
				local move = list[i]
				scores[i] = if move == hashMove
					then 1e6
					else history[band(move, 16383) + offset] - 1e5
			end
		end

		local bestMove, legal = 0, 0
		for i = 1, count do
			local pick, top = i, scores[i]
			for j = i + 1, count do
				if scores[j] > top then
					pick, top = j, scores[j]
				end
			end
			local move = list[pick]
			list[pick], scores[pick] = list[i], scores[i]
			list[i], scores[i] = move, top

			local from, flag = band(move, 127), extract(move, 17, 3)
			if not isInCheck then
				local promotion = extract(move, 14, 3)
				if promotion == 2 then
					continue
				end
				if promotion == 0 then
					local victim = if flag == 2 then 1 else abs(board[extract(move, 7, 7)])
					if base + seeValues[victim] + 180 <= alpha then
						best = max(best, base + seeValues[victim] + 180)
						continue
					end
					if seeValues[victim] < seeValues[abs(board[from])] and not x(move, 0) then
						continue
					end
				end
			elseif legal > 0 and best > -mateBound and top < -5e4 then
				break
			end

			o(move)
			if not E(from, flag, isInCheck) then
				s()
				continue
			end
			legal += 1
			local score = -H(-beta, -alpha, height + 1)
			s()
			if isStopped then
				return 0
			end
			if score > best then
				best = score
				if score > alpha then
					alpha, bestMove = score, move
					if score >= beta then
						break
					end
				end
			end
		end

		if isInCheck and legal == 0 then
			return height - mate
		end
		F(
			0,
			height,
			best,
			if best >= beta then 2 else 3,
			bestMove,
			if isInCheck then 0 else evaluation :: number
		)
		return best
	end

	local function I(): boolean
		for i = 1, 64 do
			local piece = board[squares[i]] * side
			if piece > 1 and piece < 6 then
				return true
			end
		end
		return false
	end

	local function J(slots: { number }, index: number, bonus: number)
		local value = slots[index]
		slots[index] = value + bonus - value * abs(bonus) / 16384
	end

	local function K(
		depth: number,
		alpha: number,
		beta: number,
		height: number,
		isCut: boolean,
		excluded: number
	): number
		if depth <= 0 then
			return H(alpha, beta, height)
		end
		nodes += 1
		if nodes % 32 == 0 then
			C()
		end
		if isStopped then
			return 0
		end

		local isPrincipal = beta - alpha > 1
		if height > 0 then
			if halfmoves >= 4 and D() or halfmoves >= 100 or pieceCount == 2 then
				return 0
			end
			if height >= 120 then
				return B()
			end
			alpha = max(alpha, height - mate)
			beta = min(beta, mate - height - 1)
			if alpha >= beta then
				return alpha
			end
		end

		local slot = key % tableSize + 1
		local hashMove, hashScore, hashDepth, hashBound = 0, 0, -1, 0
		local evaluation: number? = nil
		if tableKeys[slot] == key then
			local data = tableData[slot]
			hashBound, hashDepth, hashScore = data % 4, data // 4 % 256, data // 1024 - 32768
			if hashScore > mateBound then
				hashScore -= height
			elseif hashScore < -mateBound then
				hashScore += height
			end
			if
				not isPrincipal
				and excluded == 0
				and hashDepth >= depth
				and (
					hashBound == 1
					or hashBound == 2 and hashScore >= beta
					or hashBound == 3 and hashScore <= alpha
				)
			then
				return hashScore
			end
			hashMove, evaluation = tableMoves[slot], tableEvals[slot]
		end

		local isInCheck = v(kings[side + 2], -side)
		local static, isImproving = 0, false
		if isInCheck then
			staticEvals[ply + 1] = -infinity
			depth += 1
		else
			evaluation = evaluation or B()
			static = G(evaluation :: number)
			staticEvals[ply + 1] = static
			isImproving = height >= 2 and static > staticEvals[ply - 1]
			local estimate = static
			if
				hashBound == 1
				or hashBound == 2 and hashScore > static
				or hashBound == 3 and hashScore < static
			then
				estimate = hashScore
			end

			if not isPrincipal and excluded == 0 and abs(beta) < mateBound then
				if
					depth <= 8
					and estimate - 80 * depth + (if isImproving then 70 else 0) >= beta
				then
					return (estimate + beta) // 2
				end
				if depth <= 3 and estimate + 260 * depth + 60 < alpha then
					local score = H(alpha, alpha + 1, height)
					if score <= alpha then
						return score
					end
				end
				if
					depth >= 3
					and estimate >= beta
					and static >= beta - 20 * depth + 100
					and playedMoves[ply] ~= 0
					and I()
				then
					local reduction = 3 + depth // 3 + min(3, (estimate - beta) // 180)
					t()
					local score = -K(depth - reduction, -beta, 1 - beta, height + 1, not isCut, 0)
					u()
					if isStopped then
						return 0
					end
					if score >= beta then
						return if score > mateBound then beta else score
					end
				end
			end
		end

		if depth >= 4 and hashMove == 0 and excluded == 0 and (isPrincipal or isCut) then
			depth -= 1
		end

		local extension = 0
		if
			height > 0
			and depth >= 7
			and excluded == 0
			and hashMove ~= 0
			and hashDepth >= depth - 3
			and hashBound ~= 3
			and abs(hashScore) < mateBound
			and height < 60
		then
			local target = hashScore - 2 * depth
			local score = K((depth - 1) // 2, target - 1, target, height, isCut, hashMove)
			if isStopped then
				return 0
			end
			if score < target then
				extension = if not isPrincipal and score < target - 25 then 2 else 1
			elseif target >= beta then
				return target
			elseif hashScore >= beta then
				extension = -1
			end
		end

		local list, scores, quiets = moveLists[ply], scoreLists[ply], quietLists[ply]
		local colorOffset = if side == 1 then 0 else 16384
		local previous = playedMoves[ply]
		local previousRow = -1
		if previous ~= 0 then
			local previousPiece = movedPieces[ply]
			previousRow = ((if previousPiece > 0 then previousPiece else 6 - previousPiece) - 1)
				* 64
			previousRow = (previousRow + square64[extract(previous, 7, 7)]) * 768 + 1
		end
		local pieceRow = if side == 1 then -64 else 320
		local killer = killers[ply + 1]
		killers[ply + 2] = 0

		local best, bestMove, startAlpha = -infinity, 0, alpha
		local cursor, count, stage, legal, quietCount = 0, 0, 0, 0, 0
		local isSkippingQuiets = false
		if hashMove ~= 0 then
			list[1], scores[1], count = hashMove, 1e7, 1
		end

		while true do
			cursor += 1
			local pick, top = cursor, -infinity * 100
			for j = cursor, count do
				if scores[j] > top then
					pick, top = j, scores[j]
				end
			end

			if stage < 2 and (cursor > count or stage == 1 and top < 0) then
				cursor -= 1
				if stage == 0 then
					stage = 1
					local total = y(list)
					count = cursor
					local skip = hashMove
					for i = 1, total do
						local move = list[i]
						if move ~= skip then
							local victim = abs(board[extract(move, 7, 7)])
							local attacker = abs(board[band(move, 127)])
							local promotion = extract(move, 14, 3)
							local value = 1e5 + victim * 1000 - attacker * 10
							if promotion == 5 then
								value += 9000
							elseif promotion == 2 then
								value = -3e4
							elseif
								victim < attacker
								and attacker < 6
								and victim ~= 0
								and seeValues[victim] + 40 < seeValues[attacker]
							then
								if not x(move, 0) then
									value -= 1.4e5
								end
							end
							count += 1
							scores[count] = value
							quiets[count] = move
						end
					end
					for i = cursor + 1, count do
						list[i] = quiets[i]
					end
				else
					stage = 2
					if not isSkippingQuiets then
						local first = count
						local total = z(list, count, isInCheck)
						for i = first + 1, total do
							local move = list[i]
							if move ~= hashMove then
								count += 1
								list[count] = move
								if move == killer then
									scores[count] = 9e4
								else
									local value = history[band(move, 16383) + colorOffset]
									if previousRow >= 0 then
										value += followups[previousRow + pieceRow + abs(
											board[band(move, 127)]
										) * 64 + square64[extract(move, 7, 7)]]
									end
									scores[count] = value
								end
							end
						end
					end
				end
				continue
			end
			if cursor > count then
				break
			end

			local move = list[pick]
			list[pick], scores[pick] = list[cursor], scores[cursor]
			list[cursor], scores[cursor] = move, top
			if move == excluded then
				continue
			end

			local from, to, flag = band(move, 127), extract(move, 7, 7), extract(move, 17, 3)
			local isQuiet = board[to] == 0 and flag ~= 2 and extract(move, 14, 3) == 0
			if isQuiet and isSkippingQuiets then
				continue
			end

			local reduction = reductions[min(depth, 63) * 64 + min(legal + 1, 63)]
			if height > 0 and best > -mateBound and not isInCheck then
				if isQuiet then
					local reduced = max(0, depth - reduction)
					if legal >= (3 + depth * depth) // (if isImproving then 1 else 2) + 1 then
						isSkippingQuiets = true
						continue
					end
					if reduced <= 6 and static + 110 + 90 * reduced <= alpha then
						isSkippingQuiets = true
						continue
					end
					if reduced <= 6 and top < -3500 * depth then
						continue
					end
					if depth <= 7 and not x(move, -30 * reduced * reduced) then
						continue
					end
				elseif depth <= 6 and top < 0 and not x(move, -110 * depth) then
					continue
				end
			end

			o(move)
			if not E(from, flag, isInCheck) then
				s()
				continue
			end
			legal += 1
			if isQuiet then
				quietCount += 1
				quiets[quietCount] = move
			end

			local nextDepth = depth - 1 + (if move == hashMove then extension else 0)
			local score
			if legal == 1 then
				score = -K(nextDepth, -beta, -alpha, height + 1, not isPrincipal and not isCut, 0)
			else
				if
					depth >= 3
					and legal > (if isPrincipal then 3 else 2)
					and (isQuiet or top < 0)
				then
					if not isPrincipal then
						reduction += 1
					end
					if isCut then
						reduction += 1
					end
					if not isImproving then
						reduction += 1
					end
					if move == killer then
						reduction -= 1
					elseif isQuiet then
						reduction -= floor(top / 9000 + 0.5)
					end
					reduction = max(0, min(reduction - 1, nextDepth - 1))
				else
					reduction = 0
				end
				score = -K(nextDepth - reduction, -alpha - 1, -alpha, height + 1, true, 0)
				if score > alpha and reduction > 0 then
					score = -K(nextDepth, -alpha - 1, -alpha, height + 1, not isCut, 0)
				end
				if score > alpha and isPrincipal then
					score = -K(nextDepth, -beta, -alpha, height + 1, false, 0)
				end
			end
			s()
			if isStopped then
				return 0
			end

			if score > best then
				best = score
				if score > alpha then
					alpha, bestMove = score, move
					if height == 0 then
						rootMove, rootScore = move, score
					end
					if score >= beta then
						if isQuiet then
							killers[ply + 1] = move
							local bonus = min(1800, 170 * depth - 90)
							for i = 1, quietCount do
								local quiet = quiets[i]
								local amount = if quiet == move then bonus else -bonus
								J(history, band(quiet, 16383) + colorOffset, amount)
								if previousRow >= 0 then
									J(
										followups,
										previousRow
											+ pieceRow
											+ abs(board[band(quiet, 127)]) * 64
											+ square64[extract(quiet, 7, 7)],
										amount
									)
								end
							end
						end
						break
					end
				end
			end
		end

		if legal == 0 then
			return if excluded ~= 0 then alpha elseif isInCheck then height - mate else 0
		end
		if excluded == 0 then
			F(
				min(depth, 120),
				height,
				best,
				if best >= beta then 2 elseif alpha > startAlpha then 1 else 3,
				bestMove,
				evaluation or 0
			)
			if
				not isInCheck
				and abs(best) < mateBound
				and (bestMove == 0 or board[extract(bestMove, 7, 7)] == 0 and extract(
					bestMove,
					14,
					3
				) == 0)
				and not (best >= beta and best <= static)
				and not (alpha == startAlpha and best >= static)
			then
				local index = pawnKey % 16384 + (if side == 1 then 1 else 16385)
				local weight = min(depth + 1, 16) / 256
				local value = corrections[index] * (1 - weight)
					+ (best - static + corrections[index]) * weight
				corrections[index] = max(-120, min(120, value))
			end
		end
		return best
	end

	local function L(move: number): string
		return names[band(move, 127)]
			.. names[extract(move, 7, 7)]
			.. promotionNames[max(1, extract(move, 14, 3))]
	end

	local function M(uci: string): number
		local fromFile, fromRank, toFile, toRank = string.byte(uci, 1, 4)
		local from = 22 + fromFile - 97 + (fromRank - 49) * 10
		local to = 22 + toFile - 97 + (toRank - 49) * 10
		local piece = abs(board[from])
		local flag = 0
		if piece == 6 and board[to] == 4 * side then
			to = if to > from then from + 2 else from - 2
		end
		if piece == 1 then
			if abs(to - from) == 20 then
				flag = 1
			elseif fromFile ~= toFile and board[to] == 0 then
				flag = 2
			end
		elseif piece == 6 and castling ~= 0 and abs(to - from) == 2 then
			flag = if to > from then 3 else 4
		end
		return from + to * 128 + (pieceIds[string.sub(uci, 5, 5)] or 0) * 16384 + flag * 131072
	end

	local function N(fen: string, moves: { string })
		local fields = string.split(fen, " ")
		for _, square in squares do
			board[square] = 0
		end
		pieceCount, key, pawnKey, ply = 0, 0, 0, 0
		local file, rank = 0, 7
		for char in string.gmatch(fields[1], ".") do
			local id = pieceIds[string.lower(char)]
			if id then
				local square = 22 + file + rank * 10
				local piece = if char == string.lower(char) then -id else id
				board[square] = piece
				key += pieceKeys[piece + 7][square]
				if id == 1 then
					pawnKey += pieceKeys[piece + 7][square]
				end
				pieceCount += 1
				if id == 6 then
					kings[piece // 6 + 2] = square
				end
				file += 1
			elseif char == "/" then
				file, rank = 0, rank - 1
			else
				file += tonumber(char) or 0
			end
		end
		side = if fields[2] == "b" then -1 else 1
		castling = 0
		for i, letter in { "K", "Q", "k", "q" } do
			if string.find(fields[3] or "-", letter, 1, true) then
				castling += 2 ^ (i - 1)
			end
		end
		if board[26] ~= 6 or board[29] ~= 4 then
			castling = band(castling, 14)
		end
		if board[26] ~= 6 or board[22] ~= 4 then
			castling = band(castling, 13)
		end
		if board[96] ~= -6 or board[99] ~= -4 then
			castling = band(castling, 11)
		end
		if board[96] ~= -6 or board[92] ~= -4 then
			castling = band(castling, 7)
		end
		enPassant = 0
		local target = fields[4] or "-"
		if target ~= "-" then
			enPassant = 22 + string.byte(target, 1) - 97 + (string.byte(target, 2) - 49) * 10
			key += enPassantKeys[enPassant]
		end
		halfmoves = tonumber(fields[5]) or 0
		key += castlingKeys[castling + 1] + (if side == -1 then blackKey else 0)

		for _, uci in moves do
			o(M(uci))
			if halfmoves == 0 or ply > 110 then
				ply = 0
			end
		end
		halfmoves = min(halfmoves, 100)
		rootPly = ply
		A()
	end

	local function O(): (number, number)
		local list = moveLists[ply]
		local isInCheck = v(kings[side + 2], -side)
		local total = z(list, y(list), isInCheck)
		local legal, only = 0, 0
		for i = 1, total do
			o(list[i])
			if not v(kings[2 - side], side) then
				legal += 1
				only = list[i]
			end
			s()
		end
		return legal, only
	end

	local function P(options)
		local started = clock()
		nodes, isStopped = 0, false
		deadline = started + options.limit
		slice = options.slice
		sliceEnd = started + slice
		isCancelled = options.isCancelled
		for i = 1, #history do
			history[i] *= 0.5
		end
		table.clear(killers)
		for i = 1, 256 do
			killers[i] = 0
		end

		local legal, only = O()
		if legal == 0 then
			return nil
		end
		rootMove, rootScore = only, 0
		local bestMove, bestScore, stable, reached = only, 0, 0, 0
		for depth = 1, options.depth or 64 do
			local window = if depth >= 5 then 18 else infinity
			local alpha, beta =
				max(-infinity, bestScore - window), min(infinity, bestScore + window)
			while true do
				local score = K(depth, alpha, beta, 0, false, 0)
				if isStopped then
					break
				end
				if score <= alpha then
					beta = (alpha + beta) // 2
					alpha = max(-infinity, score - window)
				elseif score >= beta then
					beta = min(infinity, score + window)
				else
					break
				end
				window *= 2
			end

			if rootMove ~= bestMove then
				stable = 0
				bestMove = rootMove
				if options.onMove then
					options.onMove(L(bestMove))
				end
			else
				stable += 1
			end
			if isStopped then
				break
			end
			bestScore, reached = rootScore, depth
			local elapsed = clock() - started
			if options.onDepth then
				options.onDepth(depth, bestScore, nodes, elapsed, L(bestMove))
			end
			if
				legal == 1
				or abs(bestScore) > mateBound and depth > 2 * (mate - abs(bestScore)) + 1
			then
				break
			end
			if elapsed > options.soft * (1.3 - 0.12 * min(stable, 7)) then
				break
			end
			if options.nodes and nodes > options.nodes then
				break
			end
		end
		return L(bestMove), bestScore, reached, nodes
	end

	return { load = N, think = P }
end

local function h()
	local band, extract = bit32.band, bit32.extract
	local abs, max = math.abs, math.max
	local clock = os.clock

	local mate, infinity = 1e6, math.huge
	local values = { 100, 320, 330, 500, 950, 12000 }
	local atomicValues = { 100, 300, 310, 520, 1000, 12000 }

	local engine, definition, worth
	local deadline, sliceEnd, slice = 0, 0, 0
	local isStopped = false
	local isCancelled

	local function m(): number
		local board, side = engine.board, engine.side
		local total = 0
		for _, square in Rules.SQUARES do
			local piece = board[square]
			local kind = abs(piece)
			if kind > 0 and kind < 7 then
				local file, rank = (square - 2) % 10, (square - 22) // 10
				local color = if piece > 0 then 1 else -1
				local value = worth[kind]
				if kind == 1 then
					local advance = if color == 1 then rank - 1 else 6 - rank
					value += advance * advance * 3
				elseif kind < 6 then
					value += 12 - 2 * (abs(file * 2 - 7) + abs(rank * 2 - 7))
				elseif definition.lava then
					value -= 9 * max(abs(file * 2 - 7), abs(rank * 2 - 7))
				end
				total += value * color
			end
		end
		if definition.drops then
			local hand = engine.hand
			for i = 1, 5 do
				total += (hand[i] - hand[i + 5]) * worth[i] * 1.1
			end
		end
		if definition.checks then
			total += (engine.checks[1] ^ 2 - engine.checks[-1] ^ 2) * 160
		end
		if definition.royal == "none" then
			total = -total
		end
		return total * side
	end

	local function o(move: number): number
		local board = engine.board
		local flag = extract(move, 17, 3)
		if flag == 5 then
			return 0
		end
		local victim = abs(board[extract(move, 7, 7)])
		local score = extract(move, 14, 3) * 100
		if victim > 0 and victim < 7 and flag < 3 then
			score += victim * 1000 - abs(board[band(move, 127)])
		end
		return score
	end

	local function s(first: number?): { number }
		local moves = engine:legalMoves()
		local scores = {}
		for _, move in moves do
			scores[move] = if move == first then 1e9 else o(move)
		end
		table.sort(moves, function(a, b)
			return scores[a] > scores[b]
		end)
		return moves
	end

	local function t(depth: number, alpha: number, beta: number, height: number): number
		local now = clock()
		if now >= deadline then
			isStopped = true
		elseif now >= sliceEnd then
			slice = e(slice, task.wait())
			sliceEnd = clock() + slice
			isStopped = isCancelled()
		end
		if isStopped then
			return 0
		end

		local best = -infinity
		if depth <= 0 then
			best = m()
			if best >= beta or depth <= -4 or abs(best) > 8000 then
				return best
			end
			alpha = max(alpha, best)
		end

		local side = engine.side
		local moves = s()
		if #moves == 0 then
			local _, winner = engine:status()
			return if winner == side
				then mate - height
				elseif winner == -side then height - mate
				else 0
		end
		for _, move in moves do
			if depth <= 0 and o(move) < 1000 then
				break
			end
			if definition.duck then
				move = Variants.withDuck(move, engine:duckSquares(move)[1])
			end
			engine:makeMove(move)
			local score
			if engine.side == side then
				score = t(depth - 1, alpha, beta, height + 1)
			else
				score = -t(depth - 1, -beta, -alpha, height + 1)
			end
			engine:undoMove()
			if isStopped then
				return 0
			end
			if score > best then
				best = score
				alpha = max(alpha, score)
				if alpha >= beta then
					break
				end
			end
		end
		return best
	end

	return function(position, options): number?
		engine, definition = position, position.def or {}
		worth = if definition.royal == "atomic" then atomicValues else values
		if definition.horde then
			worth[6] = 0
		elseif definition.royal == "none" then
			worth[6] = 300
		else
			worth[6] = 12000
		end
		slice, isCancelled = options.slice, options.isCancelled
		deadline, sliceEnd = clock() + options.limit, clock() + slice
		isStopped = false

		local side = engine.side
		local bestMove = s()[1]
		if not bestMove then
			return nil
		end
		for depth = 1, 12 do
			local alpha, pick = -infinity, bestMove
			for _, move in s(bestMove) do
				local trial = move
				if definition.duck then
					trial = Variants.withDuck(move, engine:duckSquares(move)[1])
				end
				engine:makeMove(trial)
				local score
				if engine.side == side then
					score = t(depth - 1, alpha, infinity, 1)
				else
					score = -t(depth - 1, -infinity, -alpha, 1)
				end
				engine:undoMove()
				if isStopped then
					break
				end
				if score > alpha then
					alpha, pick = score, move
				end
			end
			bestMove = pick
			if isStopped or abs(alpha) > mate - 100 then
				break
			end
		end

		if definition.duck then
			deadline, isStopped = clock() + 1, false
			local lowest, placed = infinity, nil
			for _, square in engine:duckSquares(bestMove) do
				local trial = Variants.withDuck(bestMove, square)
				engine:makeMove(trial)
				local score = t(1, -infinity, lowest, 1)
				engine:undoMove()
				if isStopped then
					break
				end
				if score < lowest or not placed then
					lowest, placed = score, trial
				end
			end
			bestMove = placed or Variants.withDuck(bestMove, engine:duckSquares(bestMove)[1])
		end
		return bestMove
	end
end

local function l(network: string)
	while not (App.board and App.Cosmetics and App.root) do
		task.wait(0.2)
	end

	local window = Rayfield:CreateWindow({
		name = "Stereo",
		subtitle = "by Stereo & Madness",
		configuration = { autoSave = true, autoLoad = true, fileName = "StereoChess" },
	})

	local board = App.board
	local Painter = App.Cosmetics
	local engine = g(f(network))
	local searchVariant = h()
	local paint, playEffect = board.paint, board.playEffect

	local isPlaying, isAssisting, mode = false, false, "Think"
	local solved = { version = -1 }
	local shown = {}
	local promotions = { q = 5, r = 4, b = 3, n = 2 }

	local ownTint, targetTint = Color3.fromRGB(255, 214, 64), Color3.fromRGB(72, 214, 122)
	local replyTint, duckTint = Color3.fromRGB(236, 96, 96), Color3.fromRGB(92, 176, 255)
	local playable = { online = true, bot = true, puzzle = true, rush = true }
	local ruled = {
		atomic = true,
		giveaway = true,
		horde = true,
		torpedo = true,
		crazyhouse = true,
		duck = true,
		double = true,
		fog = true,
		lava = true,
	}

	local tinted = { Nav = true, Side = true, RightCard = true, Wide = true, Clock = true }
	local chosen, enabled = {}, {}
	local backdrop: Frame? = nil
	local dressed, natural = nil, nil
	local isDressing = false

	local function m(kind: string): string?
		return if enabled[kind] then chosen[kind] else nil
	end

	local function o(name: string, square: number?, color: Color3?)
		if square and shown[name] == square then
			return
		end
		if square or shown[name] then
			board:setTint(name, square, color, 0.35)
		end
		shown[name] = square
	end

	local function s()
		o("from")
		o("to")
		o("duck")
	end

	local function t(move: number, isReply: boolean)
		if not isAssisting then
			return
		end
		local to = Rules.SQ64[Rules.moveTo(move)]
		local from = if Rules.moveFlag(move) == 5 then nil else Rules.SQ64[Rules.moveFrom(move)]
		local duck = Rules.SQ64[Variants.moveDuck(move)]
		o("from", from, if isReply then replyTint else ownTint)
		o("to", to, if isReply then replyTint else targetTint)
		o("duck", duck, duckTint)
	end

	local function u(session, uci: string): number?
		local from = Rules.algToIndex64(string.sub(uci, 1, 2))
		local to = Rules.algToIndex64(string.sub(uci, 3, 4))
		local promotion = promotions[string.sub(uci, 5, 5)] or 0
		local ply = session.viewPly
		return session:findMoveAt(ply, from, to, promotion)
			or session:findMoveAt(ply, from, if to > from then to + 1 else to - 2, 0)
	end

	local function v(session): (number, number)
		local isDeep = mode == "Think"
		if not session.clocks or session.kind == "analysis" then
			return if isDeep then 6 else 0.5, if isDeep then 14 else 1.2
		end
		local left = session:clockFor(session.myColor or 1, workspace:GetServerTimeNow()) / 1000
		local increment = session.tc and session.tc.inc or 0
		if isDeep then
			local soft = math.min(8, left / 30 + increment * 0.7)
			return soft, math.max(0.05, math.min(soft * 2.5, left * 0.2))
		end
		local soft = math.min(0.7, left / 70 + increment * 0.3)
		return soft, math.max(0.04, math.min(soft * 2.5, left * 0.12))
	end

	local function w(session, move: number)
		local to = Rules.SQ64[Rules.moveTo(move)]
		if Rules.moveFlag(move) == 5 then
			App.commitMove(session, move, { to = to })
			return
		end
		board:commit(Rules.SQ64[Rules.moveFrom(move)], to, Rules.movePromo(move), false)
		local duck = Rules.SQ64[Variants.moveDuck(move)]
		if duck and board.pickSquare then
			board.pickSquare(duck)
		end
	end

	local function x(session)
		local version, ply, view = session.version, #session.ucis, session.viewPly
		local isAnalysis = session.kind == "analysis"
		local thinking = mode
		local isMine = isAnalysis or session:isMyTurn()
		local function y(): boolean
			return App.session ~= session
				or session.version ~= version
				or #session.ucis ~= ply
				or session.viewPly ~= view
				or session.over and not isAnalysis
				or not (isPlaying or isAssisting)
				or mode ~= thinking
				or window.unloaded
		end

		s()
		local soft, limit = v(session)
		if not isPlaying and isMine then
			soft, limit = math.max(soft, 8), math.max(limit, 16)
		elseif not isMine then
			soft, limit = if mode == "Think" then 12 else 3, 24
		end
		local slice = if mode == "Think" then 0.008 else 0.007

		local move: number? = nil
		if ruled[session.variant] then
			local position = session:newEngine(session:engineAt(view):getFen())
			if isMine then
				move = searchVariant(position, { limit = soft, slice = slice, isCancelled = y })
			end
		else
			local fen, moves = session:searchArgs()
			if session.variant == "chess960" then
				fen, moves = session:engineAt(view):getFen(), {}
			elseif #moves > view then
				table.move(moves, ply + 1, ply * 2 - view, view + 1)
			end
			engine.load(fen or Rules.START_FEN, moves)
			local uci = engine.think({
				soft = soft,
				limit = limit,
				slice = slice,
				isCancelled = y,
				onMove = function(best)
					if not y() then
						local found = u(session, best)
						if found then
							t(found, not isMine)
						end
					end
				end,
			})
			move = uci and u(session, uci)
		end

		if y() then
			return
		end
		if move then
			t(move, not isMine)
		end
		solved.session, solved.version, solved.view, solved.mode = session, version, view, mode
		solved.isAssisting = isAssisting
		if move and isPlaying and isMine and playable[session.kind] then
			task.spawn(w, session, move)
			solved.at = os.clock()
		else
			solved.at = math.huge
		end
	end

	local function z(session): boolean
		if not session or not (isPlaying or isAssisting) then
			return false
		end
		if session.kind == "analysis" then
			return isAssisting
		end
		return not session.over
			and session.viewPly == #session.ucis
			and session.myColor ~= nil
			and playable[session.kind] == true
	end

	local function A(session): boolean
		return solved.session == session
			and solved.version == session.version
			and solved.view == session.viewPly
			and solved.mode == mode
			and (solved.isAssisting or not isAssisting)
			and os.clock() - solved.at < 1.5
	end

	local function B(loadout, isOwn: boolean)
		return {
			pieces = m("pieces") or loadout.pieces,
			design = m("design") or loadout.design,
			accessory = isOwn and m("accessory") or loadout.accessory,
			effect = loadout.effect,
		}
	end

	function board:paint(label, code, isPlain)
		if not isDressing then
			paint(self, label, code, isPlain)
			return
		end
		local loadouts = self.loadouts
		if natural ~= loadouts then
			local color = App.session and App.session.myColor or 1
			natural = loadouts
			dressed = { B(loadouts[1], color ~= -1), [-1] = B(loadouts[-1], color ~= 1) }
		end
		self.loadouts = dressed
		paint(self, label, code, isPlain)
		self.loadouts = loadouts
	end

	local function C()
		natural = nil
		isDressing = (m("pieces") or m("design") or m("accessory")) ~= nil
		for square, label in board.pieces do
			board:paint(label, board.position[square])
		end
	end

	local function D(session, ply: number): boolean
		return ply > 0 and session:sideAt(ply - 1) == (session.myColor or 1)
	end

	function board:playEffect(square, id, isMate)
		local session = App.session
		if session and D(session, session.viewPly) then
			id = m("effect") or id
		end
		return playEffect(self, square, id, isMate)
	end

	local function E(session)
		local ply = session.viewPly
		local id, flags, last = m("effect"), session.flags[ply], session.lastMoves[ply]
		if not id or not flags or not last or not D(session, ply) then
			return
		end
		local isMate = flags.san ~= nil and string.find(flags.san, "#", 1, true) ~= nil
		if
			(flags.capture or isMate)
			and not App.loadoutFor(session, session:sideAt(ply - 1)).effect
		then
			playEffect(board, isMate and session.checks[ply] or last.to, id, isMate)
		end
	end

	local function F()
		local theme = Config.THEME_BY_ID[m("board")]
		if not theme then
			board:applyTheme()
			return
		end
		board.theme = theme
		for i, square in board.squares do
			local isLight = ((i - 1) % 8 + (i - 1) // 8) % 2 == 1
			square.BackgroundColor3 = if isLight then theme.light else theme.dark
		end
		Painter.styleBoard(board)
		board:layoutStatic()
	end

	local function G()
		local id = m("background")
		if backdrop then
			backdrop:Destroy()
			backdrop = nil
		end
		App.bgFrame.Visible = id == nil
		if id then
			local frame = Instance.new("Frame")
			frame.Name = "Backdrop"
			frame.Size = UDim2.fromScale(1, 1)
			frame.BorderSizePixel = 0
			frame.ZIndex = 0
			frame.Parent = App.gui
			Painter.applyBackground(frame, id)
			backdrop = frame
		end
		local roots = {}
		for _, child in App.root:GetChildren() do
			if tinted[child.Name] then
				table.insert(roots, child)
			end
		end
		Painter.tintUI(roots, id or App.cos and App.cos.eq.background)
	end

	local function H()
		local id = m("effect")
		if id then
			Painter.warmEffect(id)
		end
	end

	local info = window:CreateTab({ name = "Info" })
	info:CreateText({ name = "Dev: Stereo & Madness" })
	info:CreateText({ name = "TG: t.me/stereohi" })
	info:CreateButton({
		name = "Copy Telegram",
		callback = function()
			setclipboard("t.me/stereohi")
			window:Toast({ title = "Copied" })
		end,
	})

	local main = window:CreateTab({ name = "Main" })
	main:CreateSection({ name = "Play" })
	main:CreateToggle({
		name = "Auto Play",
		value = false,
		forgetState = true,
		callback = function(value)
			isPlaying = value
			solved.version = -1
		end,
	})
	main:CreateDropdown({
		name = "Mode",
		options = { "Think", "Fast" },
		value = "Think",
		callback = function(value)
			mode = value
		end,
	})
	main:CreateToggle({
		name = "Assistant",
		value = false,
		callback = function(value)
			isAssisting = value
			if not value then
				s()
			end
		end,
	})

	local skins = window:CreateTab({ name = "Skins" })
	local sections = {
		{ "Boards", "board", F },
		{ "Backgrounds", "background", G },
		{ "Piece Colours", "pieces", C },
		{ "Piece Designs", "design", C },
		{ "Accessories", "accessory", C },
		{ "Effects", "effect", H },
	}
	for _, section in sections do
		local title, kind, refresh = section[1], section[2], section[3]
		local options, ids = { "None" }, {}
		for _, item in Catalog.BY_TYPE[kind] or {} do
			local name = item.name
			if ids[name] then
				name = `{name} ({item.id})`
			end
			ids[name] = item.id
			table.insert(options, name)
		end

		skins:CreateSection({ name = title })
		skins:CreateDropdown({
			name = title,
			options = options,
			value = "None",
			flag = kind,
			callback = function(value)
				chosen[kind] = ids[value]
				if enabled[kind] then
					refresh()
				end
			end,
		})
		skins:CreateToggle({
			name = "Enable",
			value = false,
			flag = `{kind}Enabled`,
			callback = function(value)
				if (enabled[kind] or false) ~= value then
					enabled[kind] = value
					refresh()
				end
			end,
		})
	end

	local lastSession, lastPly = nil, 0
	task.spawn(function()
		while not window.unloaded do
			local session = App.session
			if session ~= lastSession then
				natural, lastSession, lastPly = nil, session, session and #session.ucis or 0
				if isDressing then
					C()
				end
			elseif session and #session.ucis ~= lastPly then
				local isForward = #session.ucis == lastPly + 1
				lastPly = #session.ucis
				if isForward and session.viewPly == lastPly then
					E(session)
				end
			end

			local id = m("board")
			if id and board.theme ~= Config.THEME_BY_ID[id] then
				F()
			end
			task.wait(0.05)
		end

		table.clear(enabled)
		s()
		C()
		F()
		G()
		board.paint, board.playEffect = nil, nil
	end)

	while not window.unloaded do
		local session = App.session
		if not z(session) then
			if next(shown) then
				s()
			end
			solved.version = -1
		elseif not A(session) then
			x(session)
		end
		task.wait(0.05)
	end
end

l(
	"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"
)
