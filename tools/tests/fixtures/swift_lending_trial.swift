// SPDX-License-Identifier: Apache-2.0

func firstOffset<Input: Iterable & ~Copyable & ~Escapable>(
    _ input: borrowing Input, needle: UInt8
) -> Int? where Input.Element == UInt8, Input.Failure == Never {
    var cursor = input.makeBorrowingIterator()
    var offset = 0
    while true {
        let chunk = cursor.nextSpan(maxCount: 1)
        if chunk.isEmpty { return nil }
        if chunk[0] == needle { return offset }
        offset += 1
    }
}

@_lifetime(copy input)
func firstView(_ input: Span<UInt8>, needle: UInt8) -> Span<UInt8> {
    guard let offset = firstOffset(input, needle: needle) else { return Span() }
    return input.extracting(offset..<(offset + 1))
}

func twoSteps<Input: Iterable & ~Copyable & ~Escapable>(
    _ input: borrowing Input
) -> Int where Input.Element == UInt8, Input.Failure == Never {
    var cursor = input.makeBorrowingIterator() // overlap diagnostic
    #if TRIAL_OVERLAP
    let first = cursor.nextSpan(maxCount: 1) // overlap diagnostic
    let second = cursor.nextSpan(maxCount: 1) // overlap diagnostic
    let firstValue = first.isEmpty ? 0 : Int(first[0]) // overlap diagnostic
    #elseif TRIAL_SAME_SCOPE
    let first = cursor.nextSpan(maxCount: 1) // same-scope diagnostic
    let firstValue = first.isEmpty ? 0 : Int(first[0]) // same-scope diagnostic
    let second = cursor.nextSpan(maxCount: 1) // same-scope diagnostic
    #else
    let firstValue: Int
    do {
        let first = cursor.nextSpan(maxCount: 1)
        firstValue = first.isEmpty ? 0 : Int(first[0])
    }
    let second = cursor.nextSpan(maxCount: 1)
    #endif
    return firstValue + (second.isEmpty ? 0 : Int(second[0]))
}

#if TRIAL_ESCAPE
@_lifetime(borrow input)
func firstIteratorView<Input: Iterable & ~Copyable & ~Escapable>(
    _ input: borrowing Input, needle: UInt8
) -> Span<UInt8> where Input.Element == UInt8, Input.Failure == Never {
    var cursor = input.makeBorrowingIterator() // escape diagnostic
    while true {
        let chunk = cursor.nextSpan(maxCount: 1) // escape diagnostic
        if chunk.isEmpty { return Span() }
        if chunk[0] == needle { return chunk } // escape diagnostic
    }
}
#endif

func replay() {
    let bytes: [UInt8] = [3, 8, 4]
    let input = bytes.span
    let hit = firstView(input, needle: 8)
    let exhaustionCount = firstView(input, needle: 9).count
    let emptyCount = firstView(Span<UInt8>(), needle: 8).count
    let stepSum = twoSteps(input)
    print("\(hit.count) \(hit[0]) \(exhaustionCount) \(emptyCount) \(stepSum)")
}

replay()
