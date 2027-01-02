// SPDX-License-Identifier: Apache-2.0
const DOCUMENT_URI = "untitled:playground.hf";
const MAX_SOURCE_BYTES = 65536;
const MAX_EXPRESSION_DEPTH = 64;
const MAX_BLOCK_DEPTH = 64;
const MAX_LITERAL_DIGITS = 256;
const MAX_CONSOLE_EXPRESSION_BYTES = 4096;
const MAX_STATIC_STEPS = 4096;
const MAX_EMITTED_GALLINA_BYTES = 262144;
const MAX_NAT_VALUE = 10n ** 256n - 1n;
const TYPED_LOCAL_DIAGNOSTIC =
  "local declaration needs a binding keyword before its type. Write 'let T x = e;' for an immutable local. " +
  "The wider HoldFast surface also accepts 'var T x = e;' for a mutable local";

export const EXAMPLES = {
  squares: {
    summary: "Run Square(7), then change 7 to another number and run it again.",
    expression: "Square(7)",
    valueType: "Nat",
    ranges: { Square: { value: [0, 20] } },
    suggestions: [
      { expression: "Square(7)", valueType: "Nat" },
      { expression: "Main()", valueType: "Nat" },
      { expression: "SumOfSquares(3, 4)", valueType: "Nat" },
      { expression: "Square(StartingPoint) == 49", valueType: "bool" },
    ],
    source: `module Playground;

/// Return the number multiplied by itself.
public const Nat Square(Nat value) => value * value;

/// Try Square(StartingPoint) in the Console.
public const Nat StartingPoint = 7;

/// Adds the squares of both inputs.
public Nat SumOfSquares(Nat left, Nat right)
{
    let total = Square(left) + Square(right);
    return total;
}

/// Run Main() to check that 3 squared plus 4 squared is 25.
public Nat Main() => SumOfSquares(3, 4);
`,
  },
  new: {
    summary: "Run Double(3) to get 6. Edit the function or replace this module with your own.",
    expression: "Double(3)",
    valueType: "Nat",
    suggestions: [
      { expression: "Double(3)", valueType: "Nat" },
      { expression: "Double(0)", valueType: "Nat" },
    ],
    source: `module Demo;

/// Adds a number to itself.
public Nat Double(Nat value) => value + value;
`,
  },
  branches: {
    summary: "Which values pass the test? Compare WithinLimit(10) and WithinLimit(11).",
    expression: "WithinLimit(8)",
    valueType: "bool",
    suggestions: [
      { expression: "WithinLimit(8)", valueType: "bool" },
      { expression: "WithinLimit(12)", valueType: "bool" },
      { expression: "SameSquare(6, 6)", valueType: "bool" },
      { expression: "Limit", valueType: "Nat" },
    ],
    source: `module Decisions;

/// Inclusive upper bound used by WithinLimit.
public const Nat Limit = 10;

/// Tests whether the value is at most Limit.
public bool WithinLimit(Nat value)
{
    if (value <= Limit)
    {
        return true;
    }
    else
    {
        return false;
    }
}

/// Tests whether the two inputs have equal squares.
public bool SameSquare(Nat left, Nat right)
{
    let leftSquare = left * left;
    let rightSquare = right * right;
    return leftSquare == rightSquare;
}
`,
  },
  logic: {
    summary: "Run CanProceed with 8, then change paused to true and try again.",
    expression: "CanProceed(value: 8, paused: false)",
    valueType: "bool",
    ranges: { CanProceed: { value: [0, 20] } },
    suggestions: [
      { expression: "CanProceed(value: 8, paused: false)", valueType: "bool" },
      { expression: "CanProceed(2, false)", valueType: "bool" },
      { expression: "CanProceed(20, false)", valueType: "bool" },
      { expression: "CanProceed(8, true)", valueType: "bool" },
    ],
    source: `module Logic;

/// Tests whether the value is from 3 through 9.
public bool InRange(Nat value) => value >= 3 && value < 10;

/// Allows an unpaused request with a value in range or equal to 20.
public bool CanProceed(Nat value, bool paused) => !paused && (InRange(value) || value == 20);

/// Tests whether either the natural number or the Boolean flag changed.
public bool Changed(Nat before, Nat after, bool previous, bool current)
{
    return before != after || previous != current;
}

/// Try CanProceed(2, false), CanProceed(20, false), and CanProceed(8, true).
public bool Main() => CanProceed(value: 8, paused: false);
`,
  },
  subtraction: {
    summary: "What if you use more than you have? Compare Remaining(5, 8) and Remaining(12, 5).",
    expression: "Remaining(total: 5, used: 8)",
    valueType: "Nat",
    suggestions: [
      { expression: "Remaining(total: 5, used: 8)", valueType: "Nat" },
      { expression: "Remaining(12, 5)", valueType: "Nat" },
      { expression: "Adjusted(4)", valueType: "Nat" },
      { expression: "HasRoom(5, 8)", valueType: "bool" },
    ],
    source: `module NaturalArithmetic;

/// Subtracts used from total, returning zero if used exceeds total.
public Nat Remaining(Nat total, Nat used) => Nat.SaturatingSub(total, used);

/// Check that subtracting four would leave at least zero.
public Nat Adjusted(Nat value)
{
    let scaled = value * 3 + 2;
    if (4 <= scaled)
    {
        return scaled - 4;
    }
    else
    {
        return 0;
    }
}

/// Is there any room left?
public bool HasRoom(Nat total, Nat used) => total > used;

/// Try Remaining(12, 5), Adjusted(4), and HasRoom(5, 8) in the console.
public Nat Main() => Remaining(total: 12, used: 5);
`,
  },
  division: {
    summary: "Try Groups(17, 5). In Groups, change size != 0 to count != 0 and compile. In Browser mode, look for the failing call in Problems.",
    expression: "Groups(count: 17, size: 5)",
    valueType: "Nat",
    ranges: {
      Groups: { count: [0, 100], size: [0, 20] },
      Leftover: { count: [0, 100], size: [0, 20] },
    },
    suggestions: [
      { expression: "Groups(count: 17, size: 5)", valueType: "Nat" },
      { expression: "Leftover(17, 5)", valueType: "Nat" },
      { expression: "Regroup(20, 3)", valueType: "Nat" },
      { expression: "HasFullGroup(20, 0)", valueType: "bool" },
    ],
    source: `module Grouping;

/// Counts complete groups, returning zero when the group size is zero.
public Nat Groups(Nat count, Nat size)
{
    if (size != 0)
    {
        return count / size;
    }
    else
    {
        return 0;
    }
}

/// Counts ungrouped items, returning the full count when the group size is zero.
public Nat Leftover(Nat count, Nat size)
{
    if (size != 0)
    {
        return count % size;
    }
    else
    {
        return count;
    }
}

/// Doubles the complete group count. Division and multiplication associate to the left.
public Nat Regroup(Nat count, Nat size)
{
    if (size != 0)
    {
        return count / size * 2;
    }
    else
    {
        return 0;
    }
}

/// A full group needs a positive size and enough items.
public bool HasFullGroup(Nat count, Nat size) => Groups(count, size) > 0;

/// Try Leftover(17, 5), Regroup(20, 3), and HasFullGroup(20, 0).
public Nat Main() => Groups(count: 17, size: 5);
`,
  },
  constants: {
    summary: "Process multiplies its input by Gain squared. Change Gain from 4 to 3 and run Process(5) again.",
    expression: "Process(5)",
    valueType: "Nat",
    suggestions: [
      { expression: "Process(5)", valueType: "Nat" },
      { expression: "Scale(gain: Gain, sample: 3)", valueType: "Nat" },
      { expression: "Square(Gain)", valueType: "Nat" },
    ],
    source: `module Configuration;

/// The compiler can evaluate Square on a constant input.
public const Nat Square(Nat value) => value * value;

/// The gain used by Process.
public const Nat Gain = 4;

/// The compiler must know gain in advance. The sample can arrive later.
public Nat Scale(const Nat gain, Nat sample)
{
    const Nat multiplier = Square(gain);
    return multiplier * sample;
}

/// Multiplies a sample by the configured gain squared.
public Nat Process(Nat sample) => Scale(gain: Gain, sample: sample);
`,
  },
  bindings: {
    summary: "Count uses let to name a fixed value. Try removing the underscore from 1_000.",
    expression: "Count(true)",
    valueType: "Nat",
    suggestions: [
      { expression: "Count(true)", valueType: "Nat" },
      { expression: "Count(false)", valueType: "Nat" },
      { expression: "Count(true) == 1_000", valueType: "bool" },
    ],
    source: `module Bindings;

/// Returns 1,000 for a selected item and zero otherwise.
public Nat Count(bool selected)
{
    let Nat count = 1_000;
    let bool ready = selected;
    if (ready)
    {
        return count;
    }
    else
    {
        return 0;
    }
}
`,
  },
  named: {
    summary: "Run Total(), then try Combine(left: Base, right: 24). Both add 24 to Base.",
    expression: "Total()",
    valueType: "Nat",
    suggestions: [
      { expression: "Total()", valueType: "Nat" },
      { expression: "Combine(left: Base, right: 24)", valueType: "Nat" },
      { expression: "Base == 1_000", valueType: "bool" },
    ],
    source: `module NamedArguments;

/// The underscore makes 1000 easier to read.
public const Nat Base = 1_000;

/// Parameter names document each value at a call site.
public Nat Combine(Nat left, Nat right) => left + right;

/// Adds eight to Base with Combine, then adds sixteen to the result.
public Nat Total()
{
    let Nat amount = Combine(left: Base, right: 8);
    return amount + 16;
}
`,
  },
  iteration: {
    summary: "Find the first 7 in [3, 7, 7]. Positions start at zero. Try 9 to see what happens when nothing matches.",
    label: "Indexed vector loops",
    expression: "Find(Samples(), 7)",
    valueType: "Nat",
    suggestions: [
      { expression: "Find(Samples(), 7)", valueType: "Nat" },
      { expression: "Find(Samples(), 3)", valueType: "Nat" },
      { expression: "Find(Samples(), 9)", valueType: "Nat" },
      { expression: "Find(Samples(), 9) < 3", valueType: "bool" },
    ],
    source: `module Positions;

/// Two sevens let us check that the first match wins.
public definition Vec<Nat, 3> Samples() => VCons(3, VCons(7, VCons(7, VNil<Nat>())));

/// Return the zero-based position on a hit or the vector length on a miss.
public Nat Find(Vec<Nat, 3> values, Nat key)
{
    foreach (let item, let i in values)
    {
        if (item == key)
        {
            return i;
        }
    }
    return 3;
}
`,
  },
  frames: {
    summary: "A frame can hold 255 bytes. Try a payload of 254, 255 or 256 with one header byte. Which check fails first?",
    label: "Frame sizes & typed errors",
    expression: "Fits(254, 1)",
    valueType: "bool",
    ranges: { Fits: { payload: [250, 260], header: [0, 8] } },
    suggestions: [
      { expression: "Fits(254, 1)", valueType: "bool" },
      { expression: "Fits(255, 1)", valueType: "bool" },
      { expression: "Size((255, 1)) == Err<Nat, FrameError>(FrameTooLarge)", valueType: "bool" },
      { expression: "Size((256, 1)) == Err<Nat, FrameError>(InvalidLength)", valueType: "bool" },
    ],
    source: `module Frames;

/// Distinguish a bad payload length from a frame that overflows after adding the header.
public union FrameError
{
    InvalidLength;
    FrameTooLarge;
}

/// Check a pair of byte counts before returning the total.
public definition Result<Nat, FrameError> Size((Nat, Nat) parts)
{
    let (payload, header) = parts;
    return if (payload > 255) Err<Nat, FrameError>(InvalidLength)
    else if (payload + header > 255) Err<Nat, FrameError>(FrameTooLarge)
    else Ok<Nat, FrameError>(payload + header);
}

/// Keep only the verdict when the caller does not need the reason.
public definition bool Fits(Nat payload, Nat header) => match (Size((payload, header)))
{
    Ok(total) => total <= 255, Err(_) => false,
};
`,
  },
  generic: {
    summary: "Try Identity(19) and Identity(true). HoldFast works out the type from each input.",
    label: "Generics & higher-order functions",
    expression: "HigherOrder()",
    valueType: "Nat",
    suggestions: [
      { expression: "HigherOrder()", valueType: "Nat" },
      { expression: "Identity(19)", valueType: "Nat" },
      { expression: "Identity(true)", valueType: "bool" },
    ],
    source: `module GenericFunctions;

/// TValue is inferred separately at every call.
public definition TValue Identity<TValue>(TValue value) => value;

/// Functions are values, with their own input and result types.
public definition TResult Apply<TInput, TResult>(Fn(TInput value) -> TResult function, TInput value) =>
    function(value: value);

/// Use Identity for a number and a Boolean in the same pair.
public definition (Nat, bool) DifferentTypes() =>
    (Identity(7), Identity(true));

/// Pass a function that adds one to its input.
public definition Nat HigherOrder() =>
    Apply(function: value => value + 1, value: 41);

/// Check the result with the local compiler.
public lemma Result()
    ensures HigherOrder() == 42
    proof
    {
        assert HigherOrder() == 42;
    }
`,
  },
  vectors: {
    summary: "Read from [10, 20, 30]. The index type Fin<3> allows only positions 0, 1 and 2.",
    label: "Indexed vectors & safe lookup",
    expression: "Second()",
    valueType: "Nat",
    suggestions: [
      { expression: "Second()", valueType: "Nat" },
      { expression: "Read(FZero<2>())", valueType: "Nat" },
      { expression: "Read(FSucc(FSucc(FZero<0>())))", valueType: "Nat" },
      { expression: "Second() == 20", valueType: "bool" },
    ],
    source: `module SafeLookup;

/// The length is part of the vector's type.
public definition Vec<Nat, 3> Samples() =>
    VCons(10, VCons(20, VCons(30, VNil<Nat>())));

/// Fin<3> describes exactly the three valid indices.
public definition Nat Read(Fin<3> index) => At(Samples(), index);

/// Index one selects the second value, 20.
public definition Nat Second() => Read(FSucc(FZero<1>()));

public lemma SelectedValue()
    ensures Second() == 20
    proof
    {
        assert Second() == 20;
    }

// Try Read(FZero<2>()) and Read(FSucc(FSucc(FZero<0>()))).
// Read(FZero<3>()) is rejected: Fin<4> cannot index a Vec<Nat, 3>.
`,
  },
  dependent: {
    summary: "A dependent function preserves vector length. Check the lemma with the local compiler and replay it in Rocq.",
    label: "Dependent functions & length proofs",
    expression: "PreservedValue()",
    valueType: "Nat",
    suggestions: [
      { expression: "PreservedValue()", valueType: "Nat" },
      { expression: "PreservedValue() == 42", valueType: "bool" },
      { expression: "At(Original(), FZero<0>())", valueType: "Nat" },
    ],
    source: `module LengthPreservation;

/// Copy keeps the input's element type and length.
public definition Vec<TElement, length> Copy<TElement, ghost Nat length>(Vec<TElement, length> values) => values;

/// The first argument sets the length required for the second.
public definition Fn(Nat length, Vec<Nat, length> values) -> Vec<Nat, length> Preserve() =>
    (Nat length, Vec<Nat, length> values) => values;

/// Start with a one-element vector containing 42.
public definition Vec<Nat, 1> Original() => VCons(42, VNil<Nat>());

/// Copy the vector and pass it to the dependent function at length one.
public definition Vec<Nat, 1> Preserved() =>
    Preserve()(length: 1, values: Copy(Original()));

/// Index zero is the only valid position.
public definition Nat PreservedValue() => At(Preserved(), FZero<0>());

/// Prove that the preserved vector still contains 42.
public lemma SameValue()
    ensures PreservedValue() == 42
    proof
    {
        assert PreservedValue() == 42;
    }

// In Local compiler mode, change length: 1 to length: 2 to see a length mismatch.
// Restore length: 1, then change the assertion in SameValue to compare against 41.
`,
  },
  formatting: {
    summary: "How many bytes does the message need? Compare FormatPacket(42, true).Fits and OverflowPacket(42).Fits.",
    label: "Raw strings & checked formatting",
    expression: "FormatPacket(42, true).Written",
    valueType: "Nat",
    suggestions: [
      { expression: "FormatPacket(42, true).Written", valueType: "Nat" },
      { expression: "HeaderBytes", valueType: "Nat" },
      { expression: "FormatPacket(42, true).Fits", valueType: "bool" },
      { expression: "OverflowPacket(42).Fits", valueType: "bool" },
      { expression: "FormatPacket(4_294_967_296, true).Fits", valueType: "bool" },
    ],
    source: `module CheckedFormatting;

/// The closing quotes set how much indentation to remove.
public definition Vec<Nat, 10> HeaderTag() =>
    """
    [demo-hdr]
    """;

/// Count the bytes in [demo-hdr].
public const Nat HeaderBytes = HeaderTag().ByteLength;

/// Write the header and fields into a buffer of 36 bytes.
public TextBuilder<36> FormatPacket(Nat id, bool ok)
{
    let TextBuilder<36> builder = TextBuilder.Empty();
    let TextBuilder<36> withHeader = builder.Write($"hdr={HeaderTag()} ");
    let TextBuilder<36> complete = withHeader.Write($"id=0x{id:x4} ok={ok}");
    return complete;
}

/// An append that exceeds capacity preserves the builder's existing bytes.
public TextBuilder<12> OverflowPacket(Nat id)
{
    let TextBuilder<12> tiny = TextBuilder.Empty();
    return tiny.Write($"hdr={HeaderTag()} id=0x{id:x4}");
}

public lemma DedentedHeaderLength()
    ensures HeaderBytes == 10
    proof
    {
        assert HeaderBytes == 10;
    }

public lemma LargeIdExceedsCapacity()
    ensures FormatPacket(4_294_967_296, true).Fits == false
    proof
    {
        assert FormatPacket(4_294_967_296, true).Fits == false;
    }

public lemma PacketWrites32Bytes()
    ensures FormatPacket(42, true).Written == 32
    proof
    {
        assert FormatPacket(42, true).Written == 32;
    }

public lemma SmallBufferFailsClosed()
    ensures OverflowPacket(42).Fits == false
    proof
    {
        assert OverflowPacket(42).Fits == false;
    }

// Try HeaderBytes, FormatPacket(42, true).Fits, and OverflowPacket(42).Fits.
// Standalone $"..." without builder.Write(...) is rejected.
`,
  },
  ergonomics: {
    summary: "Advance a counter and read its Remaining property. What happens if the counter is already at its limit?",
    label: "Records, properties, updates & guards",
    expression: "StepIfPositive(2, Counter(Value: 10, Limit: 5))",
    valueType: "Nat",
    suggestions: [
      { expression: "StepIfPositive(2, Counter(Value: 10, Limit: 5))", valueType: "Nat" },
      { expression: "Advance(Counter(Value: 2, Limit: 5), DefaultStep).Remaining", valueType: "Nat" },
      { expression: "Unpack(Counter(Value: 2, Limit: 5))", valueType: "Nat" },
      { expression: "Counter(Value: 5, Limit: 5).AtLimit", valueType: "bool" },
    ],
    source: `module Ergonomics;

/// Compute AtLimit and Remaining from the two stored fields.
public record Counter(Nat Value, Nat Limit)
{
    public bool AtLimit => this.Value >= this.Limit;
    public Nat Remaining => Nat.SaturatingSub(this.Limit, this.Value);
}

/// Read this property without parentheses.
public Nat DefaultStep => 1;

/// Below the limit, return a new counter with the same limit.
public definition Counter Advance(Counter counter, Nat step) =>
    if (counter.AtLimit) counter
    else counter with { Value = counter.Value + step };

/// Match the fields in order and give them local names.
public definition Nat Unpack(Counter counter) =>
    match (counter) {
        Counter(Value: current, Limit: maximum) =>
            if (current <= maximum) maximum - current else 0,
    };

/// Return early for zero. Otherwise, inspect the previous number.
public Nat StepIfPositive(Nat value, Counter counter)
{
    let Succ(previous) = value else
    {
        return counter.Value;
    }
    let Counter(Value: base, Limit: limit) = counter;
    return if (previous is Succ(inner)) base + inner + limit else base + limit;
}

public lemma AdvanceStep()
    ensures Advance(Counter(Value: 2, Limit: 5), DefaultStep).Value == 3
    proof
    {
        assert Advance(Counter(Value: 2, Limit: 5), DefaultStep).Value == 3;
    }

public lemma PropertyMatchesUnpack()
    ensures Unpack(Counter(Value: 2, Limit: 5)) == Counter(Value: 2, Limit: 5).Remaining
    proof
    {
        assert Unpack(Counter(Value: 2, Limit: 5)) == Counter(Value: 2, Limit: 5).Remaining;
    }

public lemma GuardAndBranchRefinement()
    ensures StepIfPositive(2, Counter(Value: 10, Limit: 5)) == 15
    proof
    {
        assert StepIfPositive(2, Counter(Value: 10, Limit: 5)) == 15;
    }

// Try Advance(Counter(Value: 2, Limit: 5), DefaultStep).Remaining and Unpack(Counter(Value: 2, Limit: 5)).
`,
  },
  grid: {
    summary: "Find a cell in a 4-by-8 grid. Divide its offset by 8 to recover the row and take the remainder to recover the column.",
    label: "Grid offsets & contracts",
    expression: "Offset(2, 3, 4, 8)",
    valueType: "Nat",
    suggestions: [
      { expression: "Offset(2, 3, 4, 8)", valueType: "Nat" },
      { expression: "Offset(2, 3, 4, 8) / 8", valueType: "Nat" },
      { expression: "Offset(2, 3, 4, 8) % 8", valueType: "Nat" },
      { expression: "Offset(3, 7, 4, 8)", valueType: "Nat" },
    ],
    source: `module Grid;

/// Row and column numbers start at zero. Store each row after the previous one.
public definition Nat Offset(Nat row, Nat column, Nat rows, Nat width)
    requires row < rows
    requires column < width
    ensures result < rows * width
=> row * width + column;

/// Both coordinates survive the round trip for every positive width.
public theorem RecoverCoordinates(Nat row, Nat column, Nat width)
    requires width != 0
    requires column < width
    ensures (row * width + column) / width == row
    ensures (row * width + column) % width == column
proof
{
    assert (row * width + column) / width == row;
    assert (row * width + column) % width == column;
}

// Try Offset(3, 8, 4, 8) to see which input breaks the contract.
`,
  },
  modular: {
    summary: "Move five slots from slot 6 in an eight-slot buffer. Add a full turn and compare the two destinations.",
    label: "Circular buffers & modular arithmetic",
    expression: "Slot(6, 5, 8)",
    valueType: "Nat",
    suggestions: [
      { expression: "Slot(6, 5, 8)", valueType: "Nat" },
      { expression: "Slot(6, 13, 8)", valueType: "Nat" },
      { expression: "Slot(6, 8 * 3, 8) == 6", valueType: "bool" },
      { expression: "Slot(6, 8 * 3 + 1, 8) == 6", valueType: "bool" },
    ],
    source: `module CircularBuffer;

/// The remainder wraps a position back into the buffer.
public definition Nat Slot(Nat start, Nat steps, Nat size)
    requires size != 0
    ensures result < size
=> (start + steps) % size;

/// Any number of full turns leaves the starting slot unchanged.
public theorem FullTurns(Nat start, Nat turns, Nat size)
    requires size != 0
    ensures (start + size * turns) % size == start % size
proof {}

// The local compiler tries to prove the single guarantee in proof {}.
// Change size * turns to size * turns + 1 and compile locally to see it fail.
`,
  },
  quantifiers: {
    summary: "Items 0 through 3 cost at most 5 each. Compare the total for items 3 and 3 with the total for 3 and 4.",
    label: "Price limits & guarded forall",
    expression: "PairCost(1, 3)",
    valueType: "Nat",
    suggestions: [
      { expression: "PairCost(1, 3)", valueType: "Nat" },
      { expression: "PairCost(3, 3)", valueType: "Nat" },
      { expression: "PairCost(3, 3) <= 2 * 5", valueType: "bool" },
      { expression: "PairCost(3, 4) <= 2 * 5", valueType: "bool" },
    ],
    source: `module PriceList;

/// Only the first four items qualify for the price limit of 5.
public definition Nat Price(Nat item) => item + 2;

/// The console can also try pairs outside the guaranteed range.
public definition Nat PairCost(Nat first, Nat second) => Price(first) + Price(second);

/// Apply the price limit once for each item, then add the two bounds.
public theorem PairBudget(Fn(Nat) -> Nat price, Nat size, Nat limit, Nat first, Nat second)
    requires forall (Nat i) when i < size => price(i) <= limit
    requires first < size
    requires second < size
    ensures price(first) + price(second) <= 2 * limit
proof
{
    assert price(first) + price(second) <= 2 * limit;
}

// In Local compiler mode, change second < size to second <= size.
// The guard no longer gives a price limit for every allowed second item.
`,
  },
  triangle: {
    summary: "Count dots in five rows of lengths 1 to 5. Pair two copies in opposite order to make a rectangle.",
    label: "Recursion & calc proofs",
    expression: "SumTo(5)",
    valueType: "Nat",
    suggestions: [
      { expression: "SumTo(5)", valueType: "Nat" },
      { expression: "SumTo(0)", valueType: "Nat" },
      { expression: "2 * SumTo(5) == 5 * 6", valueType: "bool" },
      { expression: "2 * SumTo(8) == 8 * 9", valueType: "bool" },
    ],
    source: `module Triangle;

/// Each call removes the last row until no rows remain.
public definition Nat SumTo(Nat n) => match (n)
{
    0 => 0, Succ(k) => SumTo(k) + Succ(k),
};

/// Put the shortest row next to the longest to get five rows of six.
public lemma DoubleTriangle()
    ensures 2 * SumTo(5) == 5 * 6
proof
{
    calc
    {
        2 * SumTo(5);
        == SumTo(5) + SumTo(5);
        == (1 + 5) + (2 + 4) + (3 + 3) + (4 + 2) + (5 + 1);
        == 5 * 6;
    }
}

// Change (3 + 3) to (3 + 2) and compile to find the first false step.
`,
  },
};

const UTF8_ENCODER = new TextEncoder();

function utf8Bytes(text) {
  return UTF8_ENCODER.encode(text);
}

export async function sha256Hex(input) {
  const bytes = typeof input === "string" ? utf8Bytes(input) : input;
  const digest = await crypto.subtle.digest("SHA-256", bytes);
  return Array.from(new Uint8Array(digest), (b) => b.toString(16).padStart(2, "0")).join("");
}

class HoldFastError extends Error {
  constructor(kind, line, column, message, unresolvedName = null) {
    super(message);
    this.kind = kind;
    this.unresolvedName = unresolvedName;
    this.line = line;
    this.column = column;
    this.message = message;
  }
}

function normalizeNewlines(text) {
  return text.replace(/\r\n/g, "\n").replace(/\r/g, "\n");
}

function checkSourceText(sourceText) {
  const bytes = utf8Bytes(sourceText);
  if (bytes.length > MAX_SOURCE_BYTES) {
    throw new HoldFastError("limit", 1, 1, `source exceeds ${MAX_SOURCE_BYTES} bytes`);
  }
  if (sourceText.startsWith("\uFEFF")) {
    throw new HoldFastError("encoding", 1, 1, "remove the initial UTF-8 byte-order mark");
  }
  const unpaired = /[\uD800-\uDFFF]/u.exec(sourceText);
  if (unpaired) {
    const lines = normalizeNewlines(sourceText.slice(0, unpaired.index)).split("\n");
    throw new HoldFastError("encoding", lines.length, Array.from(lines.at(-1)).length + 1,
                        "unpaired UTF-16 surrogate cannot be encoded as UTF-8");
  }
  return { text: sourceText, bytes };
}

function lspPositionLookup(sourceText) {
  const lines = sourceText.split(/\r\n?|\n/).map((line) => {
    if (!/[\u{10000}-\u{10ffff}]/u.test(line)) return { length: line.length };
    const offsets = [0];
    for (const point of line) offsets.push(offsets.at(-1) + point.length);
    return { length: offsets.length - 1, offsets };
  });
  return (line, column) => {
    const row = Math.max(0, Math.min(line - 1, lines.length - 1));
    const { length, offsets } = lines[row];
    const col = Math.max(0, Math.min(column - 1, length));
    return { line: row, character: offsets?.[col] ?? col };
  };
}

function endOfDocumentLspPosition(sourceText) {
  const lines = normalizeNewlines(sourceText).split("\n");
  return { line: lines.length - 1, character: lines[lines.length - 1].length };
}

const PURE_KEYWORDS = new Set([
  "module",
  "public",
  "return",
  "let",
  "const",
  "if",
  "else",
  "Nat",
  "bool",
  "true",
  "false",
]);

const PURE_UNSUPPORTED = new Set([
  "fn",
  "Bool",
  "async",
  "await",
  "effect",
  "effects",
  "handler",
  "handle",
  "resume",
  "dispose",
  "mut",
  "var",
  "unsafe",
  "borrow",
  "requires",
  "ensures",
  "restores",
  "ghost",
  "tracked",
  "grade",
  "proof",
  "owned",
  "move",
  "ref",
  "in",
  "out",
  "captures",
  "scope",
  "spawn",
  "commit",
  "on",
  "cancel",
  "region",
  "view",
  "union",
  "foreach",
]);

const PURE_TWO_CHAR_SYMBOLS = new Set(["=>", "==", "!=", "<=", ">=", "&&", "||"]);
const PURE_ONE_CHAR_SYMBOLS = new Set([
  ".",
  "{",
  "}",
  "(",
  ")",
  ",",
  ";",
  ":",
  "=",
  "+",
  "-",
  "*",
  "/",
  "%",
  "<",
  ">",
  "!",
]);
const PURE_COMPARISON_OPERATORS = new Set(["==", "!=", "<", "<=", ">", ">="]);

function unsupportedMessage(spelling) {
  const modes = {
    in: "a shared read loan",
    ref: "an initialized exclusive loan",
    out: "an exclusive initialization loan",
    owned: "consuming ownership",
    move: "an explicit ownership transfer",
  };
  if (spelling === "var") {
    return (
      "'var' declares a mutable binding and requires the wider HoldFast surface. " +
      "Use 'let' for an immutable local in the pure prototype"
    );
  }
  if (modes[spelling]) {
    return (
      `'${spelling}' requests ${modes[spelling]}; the pure Nat/bool prototype cannot check ` +
      "ownership, borrowing or resource lifetimes"
    );
  }
  return `'${spelling}' is outside the pure prototype`;
}

function makeExpr(kind, value, site, children = [], labels = []) {
  let maxChildDepth = 0;
  let maxChildNesting = 1;
  for (const child of children) {
    if (child.depth > maxChildDepth) maxChildDepth = child.depth;
    if (child.nesting > maxChildNesting) maxChildNesting = child.nesting;
  }
  const depth = maxChildDepth + (kind !== "group" ? 1 : 0);
  if (depth > MAX_EXPRESSION_DEPTH) {
    throw new HoldFastError(
      "limit",
      site.line,
      site.column,
      `expression exceeds depth ${MAX_EXPRESSION_DEPTH}`
    );
  }
  let nesting = maxChildNesting;
  if (kind === "group" || kind === "unary" || (kind === "call" && children.length > 0)) {
    nesting += 1;
  }
  if (nesting > MAX_EXPRESSION_DEPTH) {
    throw new HoldFastError(
      "limit",
      site.line,
      site.column,
      `expression nesting exceeds ${MAX_EXPRESSION_DEPTH}`
    );
  }
  return { kind, value, site, children, depth, nesting, labels };
}

function tokenizePureSource(sourceText, { allowSemicolon = true, keepComments = false } = {}) {
  checkSourceText(sourceText);
  const tokens = [];
  let index = 0;
  let line = 1;
  let column = 1;

  while (index < sourceText.length) {
    const ch = sourceText[index];
    if (ch === " " || ch === "\t") {
      index += 1;
      column += 1;
      continue;
    }
    if (ch === "\r") {
      if (sourceText[index + 1] === "\n") {
        index += 2;
      } else {
        index += 1;
      }
      line += 1;
      column = 1;
      continue;
    }
    if (ch === "\n") {
      index += 1;
      line += 1;
      column = 1;
      continue;
    }
    if (sourceText.startsWith("//", index)) {
      const start = index;
      const site = { line, column };
      while (index < sourceText.length && sourceText[index] !== "\r" && sourceText[index] !== "\n") {
        const cp = sourceText.codePointAt(index);
        index += cp > 0xffff ? 2 : 1;
        column += 1;
      }
      if (keepComments) tokens.push({ kind: "comment", text: sourceText.slice(start, index), site, offset: start });
      continue;
    }
    if (sourceText.startsWith("/*", index)) {
      throw new HoldFastError(
        "syntax",
        line,
        column,
        "block comments are not part of the pure prototype"
      );
    }
    const twoChar = sourceText.slice(index, index + 2);
    if (PURE_TWO_CHAR_SYMBOLS.has(twoChar)) {
      tokens.push({ kind: "symbol", text: twoChar, site: { line, column }, offset: index });
      index += 2;
      column += 2;
      continue;
    }
    if (PURE_ONE_CHAR_SYMBOLS.has(ch)) {
      if (!allowSemicolon && ch === ";") {
        throw new HoldFastError("syntax", line, column, "unexpected ';'");
      }
      tokens.push({ kind: "symbol", text: ch, site: { line, column }, offset: index });
      index += 1;
      column += 1;
      continue;
    }
    const rest = sourceText.slice(index);
    const wordMatch = /^[A-Za-z_][A-Za-z0-9_]*/.exec(rest);
    if (wordMatch) {
      const word = wordMatch[0];
      tokens.push({ kind: "word", text: word, site: { line, column }, offset: index });
      index += word.length;
      column += word.length;
      continue;
    }
    const decMatch = /^[0-9](?:_?[0-9])*/.exec(rest);
    if (decMatch) {
      const digits = decMatch[0];
      const nextChar = sourceText[index + digits.length] || "";
      if (/[A-Za-z0-9_]/.test(nextChar)) {
        throw new HoldFastError("syntax", line, column, "invalid numeric literal");
      }
      if (digits.replace(/_/g, "").length > MAX_LITERAL_DIGITS) {
        throw new HoldFastError(
          "limit",
          line,
          column,
          `integer literal exceeds ${MAX_LITERAL_DIGITS} digits`
        );
      }
      tokens.push({ kind: "nat", text: digits, site: { line, column }, offset: index });
      index += digits.length;
      column += digits.length;
      continue;
    }
    throw new HoldFastError("syntax", line, column, `unexpected character '${ch}'`);
  }
  tokens.push({ kind: "eof", text: "<eof>", site: { line, column }, offset: index });
  return tokens;
}

class PureParser {
  constructor(tokens) {
    this.tokens = tokens;
    this.index = 0;
    this.declarationSites = new Map();
  }

  get current() {
    return this.tokens[this.index];
  }

  peek(offset = 1) {
    return this.tokens[Math.min(this.index + offset, this.tokens.length - 1)];
  }

  advance() {
    const tok = this.current;
    this.index = Math.min(this.index + 1, this.tokens.length - 1);
    return tok;
  }

  match(kind, text = null) {
    if (this.current.kind === kind && (text === null || this.current.text === text)) {
      return this.advance();
    }
    return null;
  }

  unsupported() {
    if (this.current.kind === "word" && PURE_UNSUPPORTED.has(this.current.text)) {
      throw new HoldFastError(
        "unsupported",
        this.current.site.line,
        this.current.site.column,
        unsupportedMessage(this.current.text)
      );
    }
  }

  expect(kind, text, description = null) {
    this.unsupported();
    const tok = this.match(kind, text);
    if (!tok) {
      const label = description || `'${text}'`;
      throw new HoldFastError(
        "syntax",
        this.current.site.line,
        this.current.site.column,
        `expected ${label}, found '${this.current.text}'`
      );
    }
    return tok;
  }

  parseName(role) {
    this.unsupported();
    const tok = this.current;
    if (tok.kind !== "word") {
      throw new HoldFastError(
        "syntax",
        tok.site.line,
        tok.site.column,
        `expected ${role}, found '${tok.text}'`
      );
    }
    if (PURE_KEYWORDS.has(tok.text)) {
      throw new HoldFastError(
        "syntax",
        tok.site.line,
        tok.site.column,
        `expected ${role}, found keyword '${tok.text}'`
      );
    }
    this.advance();
    return { text: tok.text, site: tok.site, offset: tok.offset };
  }

  parseType(role) {
    this.unsupported();
    const tok = this.current;
    if (tok.kind === "word" && (tok.text === "Nat" || tok.text === "bool")) {
      this.advance();
      return tok.text;
    }
    if (tok.kind === "word" && !PURE_KEYWORDS.has(tok.text)) {
      throw new HoldFastError(
        "unsupported",
        tok.site.line,
        tok.site.column,
        `unsupported ${role} '${tok.text}'; the pure prototype supports Nat and bool`
      );
    }
    throw new HoldFastError(
      "syntax",
      tok.site.line,
      tok.site.column,
      `expected ${role}, found '${tok.text}'`
    );
  }

  parseModule() {
    this.expect("word", "module");
    const name = this.parseName("module name");
    this.expect("symbol", ";");
    const declarations = [];
    while (this.current.kind !== "eof") {
      this.unsupported();
      const pub = this.expect("word", "public", "'public' function or constant declaration");
      const constTok = this.match("word", "const");
      const result = this.parseType(constTok ? "constant or return type" : "return type");
      const declName = this.parseName(constTok ? "constant name" : "function name");
      this.declarationSites.set(`${declName.site.line}:${declName.site.column}`, pub.site);
      if (constTok && this.match("symbol", "=")) {
        const value = this.parseExpression();
        this.expect("symbol", ";");
        declarations.push({
          kind: "constant",
          name: declName,
          valueType: result,
          value,
          site: pub.site,
        });
        continue;
      }
      this.expect("symbol", "(");
      const parameters = [];
      const constParameters = new Set();
      if (!this.match("symbol", ")")) {
        while (true) {
          const isConstParam = Boolean(this.match("word", "const"));
          const parameterType = this.parseType("parameter type");
          const parameterName = this.parseName("parameter name");
          parameters.push([parameterName, parameterType]);
          if (isConstParam) {
            constParameters.add(parameterName.text);
          }
          if (this.match("symbol", ")")) break;
          this.expect("symbol", ",");
          if (this.match("symbol", ")")) break;
        }
      }
      let body;
      const bodykind = this.current.text === "=>" ? "expression" : "block";
      if (this.match("symbol", "=>")) {
        const value = this.parseExpression();
        const semi = this.expect("symbol", ";");
        body = {
          bindings: [],
          terminal: { kind: "return", value, site: value.site },
          site: semi.site,
        };
      } else {
        body = this.parseBlock(1);
      }
      declarations.push({
        kind: "function",
        name: declName,
        result,
        parameters,
        body,
        bodyKind: bodykind,
        isConst: Boolean(constTok),
        constParameters,
      });
    }
    if (declarations.length === 0) {
      throw new HoldFastError(
        "syntax",
        this.current.site.line,
        this.current.site.column,
        "expected at least one public function or constant"
      );
    }
    return { name, declarations };
  }

  parseBlock(depth) {
    if (depth > MAX_BLOCK_DEPTH) {
      throw new HoldFastError(
        "limit",
        this.current.site.line,
        this.current.site.column,
        `block nesting exceeds ${MAX_BLOCK_DEPTH}`
      );
    }
    const openTok = this.expect("symbol", "{");
    const bindings = [];
    while (!["return", "if", "}", "<eof>"].includes(this.current.text)) {
      this.unsupported();
      if (this.current.kind === "word" && this.current.text === "const") {
        const constTok = this.advance();
        const valueType = this.parseType("constant type");
        const name = this.parseName("constant name");
        this.expect("symbol", "=");
        const value = this.parseExpression();
        this.expect("symbol", ";");
        bindings.push({
          kind: "constant",
          name,
          valueType,
          value,
          site: constTok.site,
        });
        continue;
      }
      if (
        this.current.kind === "word" &&
        (this.current.text === "Nat" || this.current.text === "bool")
      ) {
        const startTok = this.current;
        throw new HoldFastError(
          "syntax",
          startTok.site.line,
          startTok.site.column,
          TYPED_LOCAL_DIAGNOSTIC
        );
      }
      if (this.current.kind === "word" && this.current.text === "let") {
        const startTok = this.advance();
        let annotation = null;
        if (
          this.current.kind === "word" &&
          (this.current.text === "Nat" || this.current.text === "bool")
        ) {
          annotation = this.parseType("local type");
        }
        const name = this.parseName("local binding name");
        this.expect("symbol", "=");
        const value = this.parseExpression();
        this.expect("symbol", ";");
        bindings.push({
          kind: "binding",
          name,
          value,
          site: startTok.site,
          annotation,
        });
        continue;
      }
      if (this.current.kind === "word" && this.peek().text === "=") {
        const name = this.parseName("variable name");
        this.expect("symbol", "=");
        const value = this.parseExpression();
        this.expect("symbol", ";");
        bindings.push({
          kind: "reassignment",
          name,
          value,
          site: name.site,
        });
        continue;
      }
      break;
    }
    if (bindings.length > MAX_BLOCK_DEPTH) {
      throw new HoldFastError(
        "limit",
        openTok.site.line,
        openTok.site.column,
        `block exceeds ${MAX_BLOCK_DEPTH} bindings`
      );
    }
    let terminal;
    if (this.match("word", "return")) {
      const value = this.parseExpression();
      this.expect("symbol", ";");
      terminal = { kind: "return", value, site: value.site };
    } else if (this.match("word", "if")) {
      const openCond = this.expect("symbol", "(");
      const condition = this.parseExpression();
      this.expect("symbol", ")");
      const thenBranch = this.parseBlock(depth + 1);
      this.expect("word", "else");
      const elseBranch = this.parseBlock(depth + 1);
      terminal = { kind: "conditional", condition, thenBranch, elseBranch, site: openCond.site };
    } else {
      this.unsupported();
      throw new HoldFastError(
        "syntax",
        this.current.site.line,
        this.current.site.column,
        `expected 'let', 'return' or 'if', found '${this.current.text}'`
      );
    }
    this.expect("symbol", "}");
    return { bindings, terminal, site: openTok.site };
  }

  parseExpression() {
    return this.parseDisjunction();
  }

  parseDisjunction() {
    let left = this.parseConjunction();
    while (this.current.kind === "symbol" && this.current.text === "||") {
      const op = this.advance();
      left = makeExpr("binary", op.text, op.site, [left, this.parseConjunction()]);
    }
    return left;
  }

  parseConjunction() {
    let left = this.parseComparison();
    while (this.current.kind === "symbol" && this.current.text === "&&") {
      const op = this.advance();
      left = makeExpr("binary", op.text, op.site, [left, this.parseComparison()]);
    }
    return left;
  }

  parseComparison() {
    let left = this.parseAdditive();
    if (this.current.kind === "symbol" && PURE_COMPARISON_OPERATORS.has(this.current.text)) {
      const op = this.advance();
      left = makeExpr("binary", op.text, op.site, [left, this.parseAdditive()]);
      if (this.current.kind === "symbol" && PURE_COMPARISON_OPERATORS.has(this.current.text)) {
        throw new HoldFastError(
          "syntax",
          this.current.site.line,
          this.current.site.column,
          "comparisons do not chain; parenthesize or combine with &&"
        );
      }
    }
    return left;
  }

  parseAdditive() {
    let left = this.parseMultiplicative();
    while (
      this.current.kind === "symbol" &&
      (this.current.text === "+" || this.current.text === "-")
    ) {
      const op = this.advance();
      left = makeExpr("binary", op.text, op.site, [left, this.parseMultiplicative()]);
    }
    return left;
  }

  parseMultiplicative() {
    let left = this.parseUnary();
    while (
      this.current.kind === "symbol" &&
      (this.current.text === "*" || this.current.text === "/" || this.current.text === "%")
    ) {
      const op = this.advance();
      left = makeExpr("binary", op.text, op.site, [left, this.parseUnary()]);
    }
    return left;
  }

  parseUnary() {
    if (this.current.kind === "symbol" && this.current.text === "!") {
      const op = this.advance();
      return makeExpr("unary", op.text, op.site, [this.parseUnary()]);
    }
    return this.parsePrimary();
  }

  parsePrimary() {
    this.unsupported();
    const tok = this.current;
    if (tok.kind === "nat") {
      this.advance();
      return makeExpr("nat", tok.text, tok.site);
    }
    if (tok.kind === "word" && (tok.text === "true" || tok.text === "false")) {
      this.advance();
      return makeExpr("bool", tok.text === "true", tok.site);
    }
    if (this.match("symbol", "(")) {
      const inner = this.parseExpression();
      this.expect("symbol", ")");
      return makeExpr("group", "", tok.site, [inner]);
    }
    if (tok.kind === "word") {
      const qualified = tok.text === "Nat" && this.peek().text === ".";
      let name;
      if (qualified) {
        this.advance();
        this.expect("symbol", ".");
        const member = this.parseName("Nat operation");
        name = { text: `Nat.${member.text}`, site: tok.site };
      } else {
        name = this.parseName("identifier");
      }
      if (this.match("symbol", "(")) {
        const args = [];
        const labels = [];
        const spans = [];
        if (!this.match("symbol", ")")) {
          while (true) {
            const start = this.current;
            let label = null;
            if (this.current.kind === "word" && this.peek().text === ":") {
              label = this.parseName("argument label");
              this.expect("symbol", ":");
            }
            labels.push(label);
            args.push(this.parseExpression());
            spans.push({ start, end: this.tokens[this.index - 1] });
            if (this.match("symbol", ")")) break;
            this.expect("symbol", ",");
            if (this.match("symbol", ")")) break;
          }
        }
        return { ...makeExpr("call", name.text, name.site, args, labels), spans,
          closing: this.tokens[this.index - 1] };
      }
      if (qualified) this.expect("symbol", "(");
      return makeExpr("name", name.text, name.site);
    }
    throw new HoldFastError(
      "syntax",
      tok.site.line,
      tok.site.column,
      `expected expression, found '${tok.text}'`
    );
  }
}

function extractPureDocumentation(lines, declarationSite) {
  const targetLineIdx = declarationSite.line - 1;
  if (targetLineIdx <= 0 || targetLineIdx >= lines.length) return null;
  const prefix = Array.from(lines[targetLineIdx]).slice(0, declarationSite.column - 1).join("");
  if (prefix.trim() !== "") return null;
  const pieces = [];
  let lineIdx = targetLineIdx - 1;
  while (lineIdx >= 0) {
    const trimmed = lines[lineIdx].replace(/^[ \t]+/, "");
    if (!trimmed.startsWith("///")) break;
    const after = trimmed.slice(3);
    pieces.push(after.startsWith(" ") ? after.slice(1) : after);
    lineIdx -= 1;
  }
  if (pieces.length === 0) return null;
  pieces.reverse();
  return pieces.join("\n");
}

const GALLINA_TYPES = Object.freeze({
  Nat: "Corelib.Init.Datatypes.nat",
  bool: "Corelib.Init.Datatypes.bool",
});
const GALLINA_TRUE = "Corelib.Init.Datatypes.true";
const GALLINA_FALSE = "Corelib.Init.Datatypes.false";
const PURE_SATURATING_SUB = "Nat.SaturatingSub";
const PURE_NAT_OPERATIONS = new Map([
  ["+", "add"], ["-", "sub"], ["*", "mul"], ["/", "div"], ["%", "modulo"],
  [PURE_SATURATING_SUB, "sub"],
]);
const NAT_PREMISES = new Map([
  ["-", "Nat subtraction requires proof that the left operand is at least the right operand. Use Nat.SaturatingSub to clamp at zero"],
  ["/", "Nat division requires proof of a nonzero divisor"],
  ["%", "Nat remainder requires proof of a nonzero divisor"],
]);

function natArithmeticError(op, site) {
  return new HoldFastError("type", site.line, site.column, NAT_PREMISES.get(op));
}

function pureArithmeticError(item, left, right) {
  const error = natArithmeticError(item.value, item.site);
  error.operation = item;
  if (left != null && right != null) error.operands = [left, right];
  return error;
}

function natArithmeticResult(op, left, right) {
  if (op === "+") return left + right;
  if (op === "*") return left * right;
  if (op === PURE_SATURATING_SUB) return left < right ? 0n : left - right;
  if (op === "-") return left < right ? null : left - right;
  if (right === 0n) return null;
  return op === "/" ? left / right : left % right;
}

function purePremise(op, left, right) {
  if ((op === "==" || op === "!=") && left > right) [left, right] = [right, left];
  return JSON.stringify([op, left, right]);
}

function pureComparisonPremises(op, left, right) {
  if (op === ">" || op === ">=") [op, left, right] = [op === ">" ? "<" : "<=", right, left];
  let inverse;
  if (op === "==" || op === "!=") inverse = purePremise(op === "==" ? "!=" : "==", left, right);
  else inverse = purePremise(op === "<" ? "<=" : "<", right, left);
  return { whenTrue: [purePremise(op, left, right)], whenFalse: [inverse] };
}

function pureProofTerm(rendered, decided) {
  return decided?.knownNat == null ? rendered : gallinaStaticValue(decided.knownNat);
}

function pureKnownComparison(op, left, right) {
  if (left == null || right == null) return undefined;
  if (op === "<") return left < right;
  if (op === "<=") return left <= right;
  if (op === ">") return left > right;
  if (op === ">=") return left >= right;
  return op === "==" ? left === right : left !== right;
}

function gallinaType(valueType) {
  return GALLINA_TYPES[valueType];
}

function gallinaStaticValue(value) {
  if (typeof value === "boolean") {
    return value ? GALLINA_TRUE : GALLINA_FALSE;
  }
  return `(${value.toString()} : ${GALLINA_TYPES.Nat})`;
}

function exprDependsOnSymbolic(expr, env) {
  const stack = [expr];
  while (stack.length > 0) {
    const current = stack.pop();
    if (current.kind === "name") {
      const local = env.get(String(current.value));
      if (local !== undefined && (local[1] === null || local[1] === undefined)) {
        return true;
      }
    }
    for (let i = current.children.length - 1; i >= 0; i -= 1) {
      stack.push(current.children[i]);
    }
  }
  return false;
}

function requirePureStatic(expr, runtimeNames) {
  const stack = [expr];
  while (stack.length) {
    const current = stack.pop();
    if (current.kind === "name" && runtimeNames.has(current.value)) {
      throw new HoldFastError(
        "unsupported", current.site.line, current.site.column,
        `required-static expression cannot depend on runtime binding '${current.value}'`
      );
    }
    for (let i = current.children.length - 1; i >= 0; i -= 1) stack.push(current.children[i]);
  }
}

function checkPureSaturatingSub(item) {
  if (item.children.length !== 2) {
    throw new HoldFastError("type", item.site.line, item.site.column,
      `'${item.value}' expects 2 arguments, got ${item.children.length}`);
  }
  if (item.labels.some((label) => label != null)) {
    throw new HoldFastError("type", item.site.line, item.site.column, `'${item.value}' takes positional arguments`);
  }
}

function checkPureCallArguments(call, signature, facts) {
  if (facts) facts.calls.set(call, signature);
  let seenNamed = false;
  for (let i = 0; i < call.children.length; i += 1) {
    const label = call.labels[i];
    if (label === null || label === undefined) {
      if (seenNamed) {
        throw new HoldFastError(
          "type",
          call.children[i].site.line,
          call.children[i].site.column,
          `positional argument in call to '${call.value}' cannot follow a named argument`
        );
      }
      continue;
    }
    seenNamed = true;
    if (i < signature.parameterNames.length && label.text === signature.parameterNames[i]) {
      if (facts && signature.parameterIds[i] !== undefined) {
        facts.reference(signature.parameterIds[i], label.site);
      }
      continue;
    }
    if (signature.parameterNames.includes(label.text)) {
      throw new HoldFastError(
        "type",
        label.site.line,
        label.site.column,
        `named argument '${label.text}:' in call to '${call.value}' must appear in parameter order`
      );
    }
    throw new HoldFastError(
      "type",
      label.site.line,
      label.site.column,
      `unknown argument label '${label.text}' in call to '${call.value}'`
    );
  }
}

class PureFacts {
  constructor(sourceText, declarationSites) {
    this.lines = sourceText.split(/\r\n?|\n/);
    this.declarationSites = declarationSites || new Map();
    this.symbols = [];
    this.occurrences = [];
    this.calls = new Map();
  }

  declare(name, kind, detail, { inferred = null } = {}) {
    const id = this.symbols.length;
    const siteKey = `${name.site.line}:${name.site.column}`;
    const declarationSite = this.declarationSites.get(siteKey);
    const documentation = declarationSite ? extractPureDocumentation(this.lines, declarationSite) : null;
    this.symbols.push({
      name: name.text,
      kind,
      detail,
      line: name.site.line,
      column: name.site.column,
      inferred,
      documentation,
    });
    this.reference(id, name.site, { declaration: true });
    return id;
  }

  reference(symbolId, site, { declaration = false } = {}) {
    this.occurrences.push({
      symbol: symbolId,
      line: site.line,
      column: site.column,
      declaration,
    });
  }

  result() {
    const indexedSymbols = this.symbols.map((symbol, oldId) => ({ oldId, symbol }));
    indexedSymbols.sort((a, b) => a.symbol.line - b.symbol.line || a.symbol.column - b.symbol.column);
    const newSymbolIds = new Map();
    const orderedSymbols = indexedSymbols.map((entry, newId) => {
      newSymbolIds.set(entry.oldId, newId);
      return entry.symbol;
    });
    const orderedOccurrences = this.occurrences
      .map((occurrence) => ({
        symbol: newSymbolIds.get(occurrence.symbol),
        line: occurrence.line,
        column: occurrence.column,
        declaration: occurrence.declaration,
      }))
      .sort((a, b) => a.line - b.line || a.column - b.column);
    const calls = [];
    for (const [call, signature] of this.calls) {
      const repeated = new Set(["Nat", "bool"].filter(
        type => signature.parameterTypes.filter(value => value === type).length > 1
      ));
      const positional = [];
      for (const [i, span] of call.spans.entries()) {
        if (call.labels[i]) break;
        const name = signature.parameterNames[i];
        const value = call.children[i];
        const hint = (repeated.has(signature.parameterTypes[i]) || value.kind === "bool")
          && !(value.kind === "name" && value.value === name);
        positional.push({ ...span, name, hint });
      }
      calls.push({ site: call.site, closing: call.closing, positional });
    }
    return { status: "ok", symbols: orderedSymbols, occurrences: orderedOccurrences, calls };
  }
}

function boundedNatural(value, site) {
  if (value > MAX_NAT_VALUE) {
    throw new HoldFastError("limit", site.line, site.column, `compile-time Nat value exceeds ${MAX_LITERAL_DIGITS} digits`);
  }
  return value;
}

class PureStaticEvaluator {
  constructor(constants, signatures, functionDeclarations, facts = null) {
    this.constants = new Map(constants);
    this.signatures = signatures;
    this.functionDeclarations = functionDeclarations;
    this.facts = facts;
    this.steps = 0;
    this.freshArgument = 0;
    this.specializationDepth = 0;
    this.guardEvaluationExhausted = false;
  }

  step(site) {
    this.steps += 1;
    if (this.steps > MAX_STATIC_STEPS) {
      throw new HoldFastError(
        "limit",
        site.line,
        site.column,
        `compile-time evaluation exceeds ${MAX_STATIC_STEPS} steps`
      );
    }
  }

  referenceCollector(recordReferences) {
    return recordReferences ? this.facts : null;
  }

  tryEvaluateGuardOperand(item, env, runtimeNames) {
    if (this.guardEvaluationExhausted || exprDependsOnSymbolic(item, env)) return null;
    const steps = this.steps;
    try {
      return this.evalExpr(item, env, runtimeNames, false);
    } catch (error) {
      if (!(error instanceof HoldFastError)) throw error;
      if (error.kind === "limit") {
        // Required static evaluation can still use its remaining work.
        this.steps = steps;
        this.guardEvaluationExhausted = true;
      } else if (![...NAT_PREMISES.values()].includes(error.message)) throw error;
      return null;
    }
  }

  evaluateConstant(declaration, recordReferences = true) {
    const value = this.evalExpr(declaration.value, new Map(), new Set(), recordReferences);
    const actual = typeof value === "boolean" ? "bool" : "Nat";
    if (actual !== declaration.valueType) {
      throw new HoldFastError(
        "type",
        declaration.site.line,
        declaration.site.column,
        `constant '${declaration.name.text}' has type ${declaration.valueType}, got ${actual}`
      );
    }
    this.constants.set(declaration.name.text, [
      declaration.valueType,
      value,
      this.facts
        ? this.facts.declare(
            declaration.name,
            "constant",
            `const ${declaration.valueType} ${declaration.name.text} = ${
              typeof value === "boolean" ? (value ? "true" : "false") : value.toString()
            }`
          )
        : -1,
    ]);
    return value;
  }

  evalBlock(block, env, runtimeNames, recordReferences) {
    const localEnv = new Map(env);
    const localRuntimeNames = new Set(runtimeNames);
    for (const stmt of block.bindings) {
      if (stmt.kind === "reassignment") {
        throw new HoldFastError(
          "unsupported",
          stmt.site.line,
          stmt.site.column,
          "reassignment is not supported in compile-time functions"
        );
      }
      const value = this.evalExpr(stmt.value, localEnv, localRuntimeNames, recordReferences);
      const actual = typeof value === "boolean" ? "bool" : "Nat";
      const expected = stmt.kind === "constant" ? stmt.valueType : stmt.annotation;
      if (expected !== null && expected !== undefined && actual !== expected) {
        const role = stmt.kind === "constant" ? "constant" : "local";
        throw new HoldFastError(
          "type",
          stmt.site.line,
          stmt.site.column,
          `${role} '${stmt.name.text}' has type ${expected}, got ${actual}`
        );
      }
      localRuntimeNames.delete(stmt.name.text);
      localEnv.set(stmt.name.text, [actual, value, -1]);
    }
    if (block.terminal.kind === "return") {
      return this.evalExpr(block.terminal.value, localEnv, localRuntimeNames, recordReferences);
    }
    const condition = this.evalExpr(block.terminal.condition, localEnv, localRuntimeNames, recordReferences);
    if (typeof condition !== "boolean") {
      throw new HoldFastError(
        "type",
        block.terminal.site.line,
        block.terminal.site.column,
        "if condition must have type bool"
      );
    }
    this.guards?.push([block.terminal.condition, condition]);
    const result = this.evalBlock(
      condition ? block.terminal.thenBranch : block.terminal.elseBranch, localEnv, localRuntimeNames, recordReferences
    );
    this.guards?.pop();
    return result;
  }

  evalExpr(item, env, runtimeNames, recordReferences) {
    this.step(item.site);
    if (item.kind === "nat") {
      const value = BigInt(String(item.value).replace(/_/g, ""));
      return boundedNatural(value, item.site);
    }
    if (item.kind === "bool") {
      return Boolean(item.value);
    }
    if (item.kind === "group") {
      return this.evalExpr(item.children[0], env, runtimeNames, recordReferences);
    }
    if (item.kind === "name") {
      const name = String(item.value);
      const local = env.get(name);
      if (local !== undefined) {
        const facts = this.referenceCollector(recordReferences);
        const [, value, symbolId] = local;
        if (facts && symbolId >= 0) facts.reference(symbolId, item.site);
        return value;
      }
      if (runtimeNames.has(name)) {
        throw new HoldFastError(
          "unsupported",
          item.site.line,
          item.site.column,
          `required-static expression cannot depend on runtime binding '${name}'`
        );
      }
      const constant = this.constants.get(name);
      if (constant !== undefined) {
        const facts = this.referenceCollector(recordReferences);
        const [, value, symbolId] = constant;
        if (facts && symbolId >= 0) facts.reference(symbolId, item.site);
        return value;
      }
      throw new HoldFastError("name", item.site.line, item.site.column, `unknown variable '${name}'`, name);
    }
    if (item.kind === "unary") {
      const operand = this.evalExpr(item.children[0], env, runtimeNames, recordReferences);
      if (typeof operand !== "boolean") {
        throw new HoldFastError(
          "type",
          item.site.line,
          item.site.column,
          "operator '!' requires a bool operand"
        );
      }
      return !operand;
    }
    if (item.kind === "call" && item.value === PURE_SATURATING_SUB) {
      checkPureSaturatingSub(item);
      const left = this.evalExpr(item.children[0], env, runtimeNames, recordReferences);
      const right = this.evalExpr(item.children[1], env, runtimeNames, recordReferences);
      if (typeof left !== "bigint" || typeof right !== "bigint") {
        throw new HoldFastError("type", item.site.line, item.site.column, `'${item.value}' requires Nat operands`);
      }
      return natArithmeticResult(item.value, left, right);
    }
    if (item.kind === "call") {
      const callee = String(item.value);
      const signature = this.signatures.get(callee);
      const declaration = this.functionDeclarations.get(callee);
      if (!signature || !declaration) {
        throw new HoldFastError(
          "name",
          item.site.line,
          item.site.column,
          `unknown function '${callee}'`,
          callee
        );
      }
      const facts = this.referenceCollector(recordReferences);
      if (facts && signature.symbol >= 0) facts.reference(signature.symbol, item.site);
      if (item.children.length !== signature.parameterTypes.length) {
        throw new HoldFastError(
          "type",
          item.site.line,
          item.site.column,
          `function '${callee}' expects ${signature.parameterTypes.length} argument(s), got ${item.children.length}`
        );
      }
      checkPureCallArguments(item, signature, facts);
      const callEnv = new Map();
      for (let i = 0; i < declaration.parameters.length; i += 1) {
        const [parameterName, parameterType] = declaration.parameters[i];
        const argumentValue = this.evalExpr(item.children[i], env, runtimeNames, recordReferences);
        const actual = typeof argumentValue === "boolean" ? "bool" : "Nat";
        if (actual !== parameterType) {
          throw new HoldFastError(
            "type",
            item.children[i].site.line,
            item.children[i].site.column,
            `argument ${i + 1} of '${callee}' expects ${parameterType}, got ${actual}`
          );
        }
        callEnv.set(parameterName.text, [parameterType, argumentValue, -1]);
      }
      const result = this.evalBlock(declaration.body, callEnv, new Set(), false);
      const actual = typeof result === "boolean" ? "bool" : "Nat";
      if (actual !== declaration.result) {
        throw new HoldFastError(
          "type",
          item.site.line,
          item.site.column,
          `return value of '${callee}' has type ${actual}, expected ${declaration.result}`
        );
      }
      return result;
    }
    const op = String(item.value);
    const left = this.evalExpr(item.children[0], env, runtimeNames, recordReferences);
    if (op === "&&" || op === "||") {
      if (typeof left !== "boolean") {
        throw new HoldFastError(
          "type",
          item.site.line,
          item.site.column,
          `operator '${op}' requires bool operands`
        );
      }
      if ((op === "&&" && !left) || (op === "||" && left)) {
        return left;
      }
      this.guards?.push([item.children[0], left]);
      const right = this.evalExpr(item.children[1], env, runtimeNames, recordReferences);
      this.guards?.pop();
      if (typeof right !== "boolean") {
        throw new HoldFastError(
          "type",
          item.site.line,
          item.site.column,
          `operator '${op}' requires bool operands`
        );
      }
      return right;
    }
    const right = this.evalExpr(item.children[1], env, runtimeNames, recordReferences);
    if (op === "==" || op === "!=") {
      if (typeof left !== typeof right) {
        throw new HoldFastError(
          "type",
          item.site.line,
          item.site.column,
          `operator '${op}' requires operands of the same type`
        );
      }
      return op === "==" ? left === right : left !== right;
    }
    if (typeof left === "boolean" || typeof right === "boolean") {
      throw new HoldFastError(
        "type",
        item.site.line,
        item.site.column,
        `operator '${op}' requires Nat operands`
      );
    }
    if (op === "<") return left < right;
    if (op === "<=") return left <= right;
    if (op === ">") return left > right;
    if (op === ">=") return left >= right;
    const value = natArithmeticResult(op, left, right);
    if (value === null) throw pureArithmeticError(item, left, right);
    return boundedNatural(value, item.site);
  }
}

function pureExpressionText(item) {
  const args = item.children.map(pureExpressionText);
  if (item.kind === "group") return `(${args[0]})`;
  if (item.kind === "unary") return `!${args[0]}`;
  if (item.kind === "binary") return `${args[0]} ${item.value} ${args[1]}`;
  if (item.kind === "call") {
    const fields = args.map((arg, i) => item.labels[i] ? `${item.labels[i].text}: ${arg}` : arg);
    return `${item.value}(${fields.join(", ")})`;
  }
  return String(item.value);
}

function counterexampleDomains(declaration, constants) {
  const candidates = new Set([0n, 1n]);
  const references = new Set();
  const pending = [declaration.body];
  for (let count = 0; count < 128 && pending.length; count++) {
    const node = pending.pop();
    if (node.kind === "nat" || node.kind === "name") {
      if (node.kind === "name") references.add(node.value);
      const value = node.kind === "nat" ? BigInt(node.value.replace(/_/g, "")) : constants.get(node.value)?.[1];
      if (typeof value === "bigint") {
        candidates.add(value);
        if (value > 0n) candidates.add(value - 1n);
        if (value < MAX_NAT_VALUE) candidates.add(value + 1n);
      }
    } else if (node.terminal) {
      const { value, condition, thenBranch, elseBranch } = node.terminal;
      pending.push(
        ...node.bindings.map(binding => binding.value),
        ...(condition ? [elseBranch, thenBranch, condition] : [value])
      );
    } else {
      pending.push(...node.children);
    }
  }
  const naturals = [...candidates];
  return declaration.parameters.map(([name, type]) => {
    const domain = type === "Nat" ? naturals : [false, true];
    // Only a complete walk can rule out a reference to this parameter.
    return pending.length || references.has(name.text) ? domain : [domain[0]];
  });
}

function addPureCounterexample(declaration, evaluator, failure) {
  if (!failure.operation || declaration.parameters.length > 8) return;
  // Only previously checked callees participate. One fresh step budget covers every trial.
  const checkedFunctions = new Map();
  for (const [name, signature] of evaluator.signatures) {
    if (signature.capturedConstants) checkedFunctions.set(name, signature.declaration);
  }
  const probe = new PureStaticEvaluator(evaluator.constants, evaluator.signatures, checkedFunctions);
  const parameterDomains = counterexampleDomains(declaration, evaluator.constants);
  const trialCount = Math.min(128, parameterDomains.reduce((product, domain) => product * domain.length, 1));
  for (let trial = 0; trial < trialCount; trial++) {
    const args = new Map();
    let combinationIndex = trial;
    declaration.parameters.forEach(([name, type], index) => {
      const domain = parameterDomains[index];
      args.set(name.text, [type, domain[combinationIndex % domain.length], -1]);
      combinationIndex = Math.floor(combinationIndex / domain.length);
    });
    probe.guards = [];
    try {
      probe.evalBlock(declaration.body, args, new Set(), false);
    } catch (error) {
      if (!(error instanceof HoldFastError) || error.kind === "limit") return;
      if (error.operation !== failure.operation || !error.operands) continue;
      const [left, right] = error.operands;
      const [leftText, rightText] = error.operation.children.map(pureExpressionText);
      const [requiredCondition, evaluatedCondition] = error.operation.value === "-"
        ? [`${leftText} >= ${rightText}`, `${left} >= ${right}`]
        : [`${rightText} != 0`, `${right} != 0`];
      const values = [...args.values()].map(([, value]) => value);
      const expression = `${declaration.name.text}(${values.join(", ")})`;
      const guards = probe.guards.slice(-8).map(([guard, result]) => `${pureExpressionText(guard)} is ${result}`);
      const lines = [
        `Counterexample ${expression}`,
        ...guards,
        `${requiredCondition} is false (${evaluatedCondition})`,
        `${leftText} ${error.operation.value} ${rightText} has operands ${left} and ${right}`,
      ];
      const message = lines.join("\n");
      if (message.length <= 4096) {
        failure.counterexample = { expression, valueType: declaration.result };
        failure.message += "\n" + message;
      }
      return;
    }
  }
}

function inferPureExpression(item, env, constants, signatures, evaluator, runtimeNames, facts, premises = []) {
  if (item.kind === "nat") {
    const knownNat = BigInt(String(item.value).replace(/_/g, ""));
    return ["Nat", gallinaStaticValue(knownNat), { knownNat, natLowerBound: knownNat }];
  }
  if (item.kind === "bool") {
    return ["bool", item.value ? GALLINA_TRUE : GALLINA_FALSE, { knownBool: item.value }];
  }
  if (item.kind === "group") {
    return inferPureExpression(
      item.children[0],
      env,
      constants,
      signatures,
      evaluator,
      runtimeNames,
      facts,
      premises
    );
  }
  if (item.kind === "name") {
    const name = String(item.value);
    const local = env.get(name);
    if (local !== undefined) {
      const [type, value, symbolId, , renderedName, bindingFacts] = local;
      if (facts && symbolId >= 0) facts.reference(symbolId, item.site);
      const knownNat = type === "Nat" && typeof value === "bigint" ? value : null;
      let decided = knownNat === null ? bindingFacts : { knownNat, natLowerBound: knownNat };
      if (type === "bool" && typeof value === "boolean") decided = { ...decided, knownBool: value };
      return [type, renderedName || `v_${name}`, decided];
    }
    const constant = constants.get(name);
    if (constant !== undefined) {
      const [type, value, symbolId] = constant;
      if (facts && symbolId >= 0) facts.reference(symbolId, item.site);
      const decided = type === "Nat" ? { knownNat: value, natLowerBound: value }
        : { knownBool: value };
      return [type, `c_${name}`, decided];
    }
    throw new HoldFastError("name", item.site.line, item.site.column, `unknown variable '${name}'`, name);
  }
  if (item.kind === "call" && item.value === PURE_SATURATING_SUB) {
    checkPureSaturatingSub(item);
  } else if (item.kind === "call") {
    const callee = String(item.value);
    const signature = signatures.get(callee);
    if (!signature) {
      throw new HoldFastError("name", item.site.line, item.site.column, `unknown function '${callee}'`, callee);
    }
    if (facts && signature.symbol >= 0) facts.reference(signature.symbol, item.site);
    if (item.children.length !== signature.parameterTypes.length) {
      throw new HoldFastError(
        "type",
        item.site.line,
        item.site.column,
        `function '${callee}' expects ${signature.parameterTypes.length} argument(s), got ${item.children.length}`
      );
    }
    checkPureCallArguments(item, signature, facts);
    const staticEnv = new Map();
    for (const [name, [type, value, symbolId]] of env.entries()) {
      if (value !== null && value !== undefined) {
        staticEnv.set(name, [type, value, symbolId]);
      }
    }
    const renderedArgs = [];
    const closedStaticArgs = new Map();
    let canSpecialize = signature.constParameterIndices.size > 0;
    for (let i = 0; i < item.children.length; i += 1) {
      const child = item.children[i];
      const expected = signature.parameterTypes[i];
      const [actual, rendered] = inferPureExpression(
        child,
        env,
        constants,
        signatures,
        evaluator,
        runtimeNames,
        facts,
        premises
      );
      if (actual !== expected) {
        throw new HoldFastError(
          "type",
          child.site.line,
          child.site.column,
          `argument ${i + 1} of '${callee}' expects ${expected}, got ${actual}`
        );
      }
      if (signature.constParameterIndices.has(i)) {
        requirePureStatic(child, runtimeNames);
        if (!exprDependsOnSymbolic(child, env)) {
          const argumentValue = evaluator.evalExpr(child, staticEnv, runtimeNames, false);
          closedStaticArgs.set(signature.parameterNames[i], argumentValue);
        } else {
          canSpecialize = false;
        }
      }
      renderedArgs.push(rendered);
    }
    if (canSpecialize && signature.declaration && signature.capturedConstants) {
      const specializedEnv = new Map();
      const argBindings = [];
      for (let i = 0; i < signature.declaration.parameters.length; i += 1) {
        const [parameterName, parameterType] = signature.declaration.parameters[i];
        if (closedStaticArgs.has(parameterName.text)) {
          const argumentValue = closedStaticArgs.get(parameterName.text);
          specializedEnv.set(parameterName.text, [parameterType, argumentValue, -1, true, gallinaStaticValue(argumentValue)]);
        } else {
          const fresh = `holdfast_arg_${evaluator.freshArgument}`;
          evaluator.freshArgument += 1;
          argBindings.push([fresh, renderedArgs[i]]);
          specializedEnv.set(parameterName.text, [parameterType, null, -1, false, fresh]);
        }
      }
      let specializedBody;
      evaluator.specializationDepth += 1;
      try {
        specializedBody = checkPureBlock(
          signature.declaration.body, specializedEnv, new Set(specializedEnv.keys()), signature.result,
          signature.capturedConstants, signatures, evaluator, null
        );
      } finally {
        evaluator.specializationDepth -= 1;
      }
      for (let i = argBindings.length - 1; i >= 0; i -= 1) {
        const [fresh, argGallina] = argBindings[i];
        specializedBody = `(let ${fresh} := ${argGallina} in ${specializedBody})`;
      }
      return [signature.result, specializedBody];
    }
    const target = `f_${callee}`;
    return [signature.result, renderedArgs.length > 0 ? `(${target} ${renderedArgs.join(" ")})` : target];
  }
  if (item.kind === "unary") {
    const [operandType, rendered, operand] = inferPureExpression(
      item.children[0],
      env,
      constants,
      signatures,
      evaluator,
      runtimeNames,
      facts,
      premises
    );
    if (operandType !== "bool") {
      throw new HoldFastError(
        "type",
        item.site.line,
        item.site.column,
        "operator '!' requires a bool operand"
      );
    }
    return ["bool", `(if ${rendered} then ${GALLINA_FALSE} else ${GALLINA_TRUE})`, {
      knownBool: operand?.knownBool == null ? undefined : !operand.knownBool,
      whenTrue: operand?.whenFalse, whenFalse: operand?.whenTrue,
    }];
  }
  const op = String(item.value);
  const [leftType, renderedLeft, left] = inferPureExpression(
    item.children[0],
    env,
    constants,
    signatures,
    evaluator,
    runtimeNames,
    facts,
    premises
  );
  let rightPremises = premises;
  if (op === "&&" && left?.whenTrue) rightPremises = [...premises, ...left.whenTrue];
  if (op === "||" && left?.whenFalse) rightPremises = [...premises, ...left.whenFalse];
  const [rightType, renderedRight, right] = inferPureExpression(
    item.children[1],
    env,
    constants,
    signatures,
    evaluator,
    runtimeNames,
    facts,
    rightPremises
  );
  const leftTerm = pureProofTerm(renderedLeft, left);
  const rightTerm = pureProofTerm(renderedRight, right);
  if (PURE_NAT_OPERATIONS.has(op)) {
    if (leftType !== "Nat" || rightType !== "Nat") {
      throw new HoldFastError(
        "type",
        item.site.line,
        item.site.column,
        `operator '${op}' requires Nat operands`
      );
    }
    const hasPremise = (relation, x, y) => premises.includes(purePremise(relation, x, y));
    const closedValue = (child) => exprDependsOnSymbolic(child, env)
      ? null : evaluator.evalExpr(child, env, runtimeNames, false);
    const leftLowerBound = left?.natLowerBound ?? 0n;
    const rightLowerBound = right?.natLowerBound ?? 0n;
    if (op === "-" && !(leftTerm === rightTerm || (right?.knownNat != null && leftLowerBound >= right.knownNat)
        || hasPremise("<=", rightTerm, leftTerm) || hasPremise("<", rightTerm, leftTerm) || hasPremise("==", leftTerm, rightTerm))) {
      const bound = closedValue(item.children[1]);
      if (bound === null || (leftLowerBound < bound && (closedValue(item.children[0]) ?? -1n) < bound)) {
        throw pureArithmeticError(item);
      }
    }
    if (op === "/" || op === "%") {
      const zero = gallinaStaticValue(0n);
      const one = gallinaStaticValue(1n);
      const divisorIsNonzero = rightLowerBound > 0n || hasPremise("<", zero, rightTerm) || hasPremise("<=", one, rightTerm)
        || hasPremise("==", one, rightTerm) || hasPremise("!=", zero, rightTerm);
      if (!divisorIsNonzero && (closedValue(item.children[1]) ?? 0n) === 0n) throw pureArithmeticError(item);
    }
    let knownNat = left?.knownNat == null || right?.knownNat == null ? null
      : natArithmeticResult(op, left.knownNat, right.knownNat);
    if (knownNat > MAX_NAT_VALUE) knownNat = null;
    let natLowerBound = knownNat ?? 0n;
    if (op === "+") natLowerBound = leftLowerBound + rightLowerBound;
    if (op === "*") natLowerBound = leftLowerBound * rightLowerBound;
    if (natLowerBound > MAX_NAT_VALUE) natLowerBound = MAX_NAT_VALUE;
    return [
      "Nat",
      `(Corelib.Init.Nat.${PURE_NAT_OPERATIONS.get(op)} ${renderedLeft} ${renderedRight})`,
      { knownNat, natLowerBound },
    ];
  }
  const decideNaturalComparison = () => {
    let leftValue = left?.knownNat;
    let rightValue = right?.knownNat;
    if (evaluator.specializationDepth) {
      leftValue ??= evaluator.tryEvaluateGuardOperand(item.children[0], env, runtimeNames);
      if (leftValue != null) rightValue ??= evaluator.tryEvaluateGuardOperand(item.children[1], env, runtimeNames);
    }
    return { ...pureComparisonPremises(op, leftTerm, rightTerm), knownBool: pureKnownComparison(op, leftValue, rightValue) };
  };
  if (op === "<" || op === "<=" || op === ">" || op === ">=") {
    if (leftType !== "Nat" || rightType !== "Nat") {
      throw new HoldFastError(
        "type",
        item.site.line,
        item.site.column,
        `operator '${op}' requires Nat operands`
      );
    }
    const decided = decideNaturalComparison();
    if (op === "<") return ["bool", `(Corelib.Init.Nat.ltb ${renderedLeft} ${renderedRight})`, decided];
    if (op === "<=") return ["bool", `(Corelib.Init.Nat.leb ${renderedLeft} ${renderedRight})`, decided];
    const comparisonFunction = op === ">" ? "ltb" : "leb";
    return [
      "bool",
      `(let holdfast_cmp_left := ${renderedLeft} in let holdfast_cmp_right := ${renderedRight} in Corelib.Init.Nat.${comparisonFunction} holdfast_cmp_right holdfast_cmp_left)`,
      decided,
    ];
  }
  if (op === "==" || op === "!=") {
    if (leftType !== rightType) {
      throw new HoldFastError(
        "type",
        item.site.line,
        item.site.column,
        `operator '${op}' requires operands of the same type`
      );
    }
    const equalityTest =
      leftType === "Nat"
        ? `(Corelib.Init.Nat.eqb ${renderedLeft} ${renderedRight})`
        : `(let holdfast_eq_left := ${renderedLeft} in let holdfast_eq_right := ${renderedRight} in if holdfast_eq_left then holdfast_eq_right else (if holdfast_eq_right then ${GALLINA_FALSE} else ${GALLINA_TRUE}))`;
    return [
      "bool",
      op === "==" ? equalityTest : `(if ${equalityTest} then ${GALLINA_FALSE} else ${GALLINA_TRUE})`,
      leftType === "Nat" ? decideNaturalComparison()
        : { knownBool: pureKnownComparison(op, left?.knownBool, right?.knownBool) },
    ];
  }
  if (leftType !== "bool" || rightType !== "bool") {
    throw new HoldFastError(
      "type",
      item.site.line,
      item.site.column,
      `operator '${op}' requires bool operands`
    );
  }
  const truths = [left?.knownBool, right?.knownBool];
  const knownBool = op === "&&" ? (truths.includes(false) ? false : truths.every((value) => value === true) || undefined)
    : (truths.includes(true) ? true : truths.every((value) => value === false) ? false : undefined);
  return [
    "bool",
    op === "&&"
      ? `(if ${renderedLeft} then ${renderedRight} else ${GALLINA_FALSE})`
      : `(if ${renderedLeft} then ${GALLINA_TRUE} else ${renderedRight})`,
    op === "&&" ? { knownBool, whenTrue: [...(left?.whenTrue ?? []), ...(right?.whenTrue ?? [])] }
      : { knownBool, whenFalse: [...(left?.whenFalse ?? []), ...(right?.whenFalse ?? [])] },
  ];
}

function checkPureBlock(
  block,
  env,
  immutable,
  expected,
  constants,
  signatures,
  evaluator,
  facts,
  premises = []
) {
  const localEnv = new Map(env);
  const localImmutable = new Set(immutable);
  const bindingPairs = [];
  const runtimeNames = new Set();
  for (const [name, [, value, , isConst]] of localEnv.entries()) {
    if ((value === null || value === undefined) && !isConst) runtimeNames.add(name);
  }
  for (const stmt of block.bindings) {
    if (stmt.kind === "reassignment") {
      if (localImmutable.has(stmt.name.text)) {
        throw new HoldFastError(
          "unsupported",
          stmt.site.line,
          stmt.site.column,
          `cannot reassign immutable binding '${stmt.name.text}' in the pure prototype. Declare a mutable local with 'var' in the wider HoldFast surface`
        );
      }
      throw new HoldFastError(
        "name",
        stmt.site.line,
        stmt.site.column,
        `unknown variable '${stmt.name.text}'`
      );
    }
    if (localEnv.has(stmt.name.text)) {
      throw new HoldFastError("name", stmt.name.site.line, stmt.name.site.column,
        `duplicate local binding '${stmt.name.text}'`);
    }
    const staticEnv = new Map();
    for (const [name, [type, value, symbolId]] of localEnv.entries()) {
      if (value !== null && value !== undefined) staticEnv.set(name, [type, value, symbolId]);
    }
    if (stmt.kind === "constant") {
      const [inferredType, renderedInit, decided] = inferPureExpression(
        stmt.value,
        localEnv,
        constants,
        signatures,
        evaluator,
        runtimeNames,
        facts,
        premises
      );
      if (inferredType !== stmt.valueType) {
        throw new HoldFastError(
          "type",
          stmt.site.line,
          stmt.site.column,
          `constant '${stmt.name.text}' has type ${stmt.valueType}, got ${inferredType}`
        );
      }
      requirePureStatic(stmt.value, runtimeNames);
      const dependsOnSymbolic = exprDependsOnSymbolic(stmt.value, localEnv);
      const value = dependsOnSymbolic ? null : evaluator.evalExpr(stmt.value, staticEnv, runtimeNames, false);
      const detail = dependsOnSymbolic
        ? `const ${stmt.valueType} ${stmt.name.text}`
        : `const ${stmt.valueType} ${stmt.name.text} = ${value}`;
      const symbolId = facts ? facts.declare(stmt.name, "constant", detail) : -1;
      localEnv.set(stmt.name.text, [
        stmt.valueType,
        value,
        symbolId,
        true,
        null,
        decided,
      ]);
      localImmutable.add(stmt.name.text);
      runtimeNames.delete(stmt.name.text);
      const rhs = dependsOnSymbolic ? renderedInit : gallinaStaticValue(value);
      bindingPairs.push([stmt.name.text, rhs]);
      continue;
    }
    const [inferredType, rendered, decided] = inferPureExpression(
      stmt.value,
      localEnv,
      constants,
      signatures,
      evaluator,
      runtimeNames,
      facts,
      premises
    );
    if (stmt.annotation !== null && stmt.annotation !== undefined && inferredType !== stmt.annotation) {
      throw new HoldFastError(
        "type",
        stmt.site.line,
        stmt.site.column,
        `local '${stmt.name.text}' has type ${stmt.annotation}, got ${inferredType}`
      );
    }
    const symbolId = facts
      ? facts.declare(stmt.name, "variable", `${stmt.name.text}: ${inferredType}`, {
          inferred: stmt.annotation === null ? null : false,
        })
      : -1;
    localEnv.set(stmt.name.text, [inferredType, null, symbolId, false, null, decided]);
    localImmutable.add(stmt.name.text);
    runtimeNames.add(stmt.name.text);
    bindingPairs.push([stmt.name.text, rendered]);
  }
  let body;
  if (block.terminal.kind === "return") {
    const [inferredType, rendered] = inferPureExpression(
      block.terminal.value,
      localEnv,
      constants,
      signatures,
      evaluator,
      runtimeNames,
      facts,
      premises
    );
    if (inferredType !== expected) {
      throw new HoldFastError(
        "type",
        block.terminal.site.line,
        block.terminal.site.column,
        `return value has type ${inferredType}, expected ${expected}`
      );
    }
    body = rendered;
  } else {
    const [conditionType, renderedCondition, condition] = inferPureExpression(
      block.terminal.condition,
      localEnv,
      constants,
      signatures,
      evaluator,
      runtimeNames,
      facts,
      premises
    );
    if (conditionType !== "bool") {
      throw new HoldFastError(
        "type",
        block.terminal.site.line,
        block.terminal.site.column,
        "if condition must have type bool"
      );
    }
    const checkBranch = (branch, guard) => checkPureBlock(
      branch,
      localEnv,
      localImmutable,
      expected,
      constants,
      signatures,
      evaluator,
      facts,
      [...premises, ...(guard ?? [])]
    );
    if (evaluator.specializationDepth && condition?.knownBool != null) {
      // The source definition has already checked both branches.
      body = condition.knownBool ? checkBranch(block.terminal.thenBranch, condition.whenTrue)
        : checkBranch(block.terminal.elseBranch, condition.whenFalse);
    } else {
      const thenBody = checkBranch(block.terminal.thenBranch, condition?.whenTrue);
      const elseBody = checkBranch(block.terminal.elseBranch, condition?.whenFalse);
      body = `(if ${renderedCondition} then ${thenBody} else ${elseBody})`;
    }
  }
  for (let i = bindingPairs.length - 1; i >= 0; i -= 1) {
    const [bindingName, rhs] = bindingPairs[i];
    body = `(let v_${bindingName} := ${rhs} in ${body})`;
  }
  return body;
}

let cachedPureSyntax = null;

function syntaxReference(syntax) {
  return typeof globalThis.WeakRef === "function" ? new globalThis.WeakRef(syntax) : null;
}

function parsePureModule(sourceText) {
  const cached = cachedPureSyntax?.deref();
  if (cached?.sourceText === sourceText) return cached;
  const parser = new PureParser(tokenizePureSource(sourceText));
  const syntax = { sourceText, parsed: parser.parseModule(), declarationSites: parser.declarationSites };
  cachedPureSyntax = syntaxReference(syntax);
  return syntax;
}

function translatePureSource(sourceText, collectFacts = false, { sourceHash = "" } = {}) {
  const { parsed, declarationSites } = parsePureModule(sourceText);
  const facts = collectFacts ? new PureFacts(sourceText, declarationSites) : null;
  const declarations = new Set();
  const constants = new Map();
  const signatures = new Map();
  const functionDeclarations = new Map();

  for (const item of parsed.declarations) {
    if (declarations.has(item.name.text)) {
      throw new HoldFastError(
        "name",
        item.name.site.line,
        item.name.site.column,
        `duplicate declaration '${item.name.text}'`
      );
    }
    declarations.add(item.name.text);
    if (item.kind === "constant") {
      continue;
    }
    const seenParameterNames = new Set();
    const parameterIds = [];
    for (const [parameterName, parameterType] of item.parameters) {
      if (seenParameterNames.has(parameterName.text)) {
        throw new HoldFastError(
          "name",
          parameterName.site.line,
          parameterName.site.column,
          `duplicate parameter '${parameterName.text}' in '${item.name.text}'`
        );
      }
      seenParameterNames.add(parameterName.text);
      const prefix = item.constParameters.has(parameterName.text) ? "const " : "";
      parameterIds.push(
        facts ? facts.declare(parameterName, "parameter", `${prefix}${parameterName.text}: ${parameterType}`) : -1
      );
    }
    const parameterList = item.parameters
      .map(
        ([parameterName, parameterType]) =>
          `${item.constParameters.has(parameterName.text) ? "const " : ""}${parameterType} ${parameterName.text}`
      )
      .join(", ");
    const qualifier = item.isConst ? "const " : "";
    const functionSymbolId = facts
      ? facts.declare(
          item.name,
          "function",
          `public ${qualifier}${item.result} ${item.name.text}(${parameterList})`
        )
      : -1;
    const constParameterIndices = new Set();
    item.parameters.forEach(([parameterName], index) => {
      if (item.constParameters.has(parameterName.text)) constParameterIndices.add(index);
    });
    signatures.set(item.name.text, {
      parameterTypes: item.parameters.map(([, parameterType]) => parameterType),
      parameterNames: item.parameters.map(([parameterName]) => parameterName.text),
      parameterIds,
      result: item.result,
      symbol: functionSymbolId,
      isConst: item.isConst,
      constParameterIndices,
      declaration: item,
      capturedConstants: null,
    });
    functionDeclarations.set(item.name.text, item);
  }

  const evaluator = new PureStaticEvaluator(constants, signatures, functionDeclarations, facts);
  const definitions = [];

  for (const item of parsed.declarations) {
    if (item.kind === "constant") {
      inferPureExpression(item.value, new Map(), evaluator.constants, signatures, evaluator, new Set(), null);
      const value = evaluator.evaluateConstant(item);
      definitions.push(
        `Definition c_${item.name.text} : ${gallinaType(item.valueType)} :=\n  ${gallinaStaticValue(value)}.`
      );
      continue;
    }
    const signature = signatures.get(item.name.text);
    const parameterEnv = new Map();
    const binders = [];
    for (let i = 0; i < item.parameters.length; i += 1) {
      const [parameterName, parameterType] = item.parameters[i];
      const isConstParam = item.constParameters.has(parameterName.text);
      parameterEnv.set(parameterName.text, [parameterType, null, signature.parameterIds[i], isConstParam]);
      binders.push(` (v_${parameterName.text} : ${gallinaType(parameterType)})`);
    }
    const immutableNames = new Set([
      ...parameterEnv.keys(),
      ...evaluator.constants.keys(),
    ]);
    let renderedBody;
    try {
      renderedBody = checkPureBlock(item.body, parameterEnv, immutableNames, item.result,
        evaluator.constants, signatures, evaluator, facts);
    } catch (error) {
      if (error instanceof HoldFastError) addPureCounterexample(item, evaluator, error);
      throw error;
    }
    if (item.isConst) {
      const sample = new Map();
      for (const [parameterName, parameterType] of item.parameters) {
        sample.set(parameterName.text, [parameterType, parameterType === "Nat" ? 0n : false, -1]);
      }
      const probe = new PureStaticEvaluator(evaluator.constants, signatures, functionDeclarations);
      const sampleResult = probe.evalBlock(item.body, sample, new Set(), false);
      const actual = typeof sampleResult === "boolean" ? "bool" : "Nat";
      if (actual !== item.result) {
        throw new HoldFastError(
          "type",
          item.name.site.line,
          item.name.site.column,
          `return value of '${item.name.text}' has type ${actual}, expected ${item.result}`
        );
      }
    }
    signature.capturedConstants = new Map(evaluator.constants);
    definitions.push(
      `Definition f_${item.name.text}${binders.join("")} : ${gallinaType(item.result)} :=\n  ${renderedBody}.`
    );
  }
  const moduleName = parsed.name.text.includes("_")
    ? "HoldFastEncoded_" + Array.from(utf8Bytes(parsed.name.text), (byte) => byte.toString(16).padStart(2, "0")).join("")
    : "HoldFast_" + parsed.name.text.replaceAll(".", "_");
  const header =
    "(* SPDX-License-" +
    "Identifier: Apache-2.0 *)\n" +
    `(* HoldFast pure prototype: unqualified. Source SHA256: ${sourceHash} *)\n` +
    "From Corelib Require Import Init.Datatypes Init.Nat.\n\n" +
    `Module ${moduleName}.\n\n`;
  const footer = `\n\nEnd ${moduleName}.\n`;
  const gallina = `${header}${definitions.join("\n\n")}${footer}`;
  if (utf8Bytes(gallina).length > MAX_EMITTED_GALLINA_BYTES) {
    throw new HoldFastError(
      "limit",
      parsed.name.site.line,
      parsed.name.site.column,
      `emitted Gallina exceeds ${MAX_EMITTED_GALLINA_BYTES} bytes`
    );
  }
  return {
    module: parsed.name.text,
    gallina,
    parsed,
    declarationSites,
    facts: facts ? facts.result() : null,
  };
}

function validateConsoleExpression(expressionText, valueType) {
  if (valueType !== "Nat" && valueType !== "bool") {
    throw new HoldFastError("type", 1, 1, "expression: expected Nat or bool result type");
  }
  if (typeof expressionText !== "string") {
    throw new HoldFastError("syntax", 1, 1, "expression: expected UTF-8 text");
  }
  if (utf8Bytes(expressionText).length > MAX_CONSOLE_EXPRESSION_BYTES) {
    throw new HoldFastError(
      "limit",
      1,
      1,
      `expression: exceeds ${MAX_CONSOLE_EXPRESSION_BYTES} UTF-8 bytes`
    );
  }
}

function isPascalCase(text) {
  return /^[A-Z][A-Za-z0-9]*$/.test(text);
}

function isCamelCase(text) {
  return /^[a-z][A-Za-z0-9]*$/.test(text);
}

function collectPureFormatParts(sourceText) {
  const source = normalizeNewlines(sourceText);
  const tokens = tokenizePureSource(source, { keepComments: true }).filter((t) => t.kind !== "eof");
  return tokens.map((token, index) => {
    const previous = tokens[index - 1];
    const blankBefore = !!previous && token.site.line > previous.site.line + 1;
    const inline = token.kind === "comment" && !!previous && token.site.line === previous.site.line;
    return { ...token, blankBefore, inline };
  });
}

function renderPureParts(parts) {
  const lines = [];
  let current = "";
  let indent = 0;
  let complete = false;
  let previous;

  function flush() {
    if (current) lines.push("    ".repeat(indent) + current);
    current = "";
  }
  function blank() {
    flush();
    if (lines.length && lines.at(-1) !== "") lines.push("");
  }
  for (const part of parts) {
    const spelling = part.text;
    if (previous?.kind === "comment" && part.blankBefore) blank();
    if (part.kind === "comment") {
      if (part.inline && current) {
        current = current.trimEnd() + " " + spelling;
        flush();
      } else if (part.inline && lines.length) {
        while (lines.at(-1) === "") lines.pop();
        lines[lines.length - 1] += " " + spelling;
      } else {
        flush();
        if (!indent && complete) blank();
        complete = false;
        lines.push("    ".repeat(indent) + spelling);
      }
    } else {
      if (!indent && complete) blank();
      complete = false;
      if (spelling === "{" || spelling === "}") {
        flush();
        if (spelling === "}") indent -= 1;
        lines.push("    ".repeat(indent) + spelling);
        if (spelling === "{") indent += 1;
        complete = indent === 0;
      } else if (spelling === ";") {
        current = current.trimEnd() + ";";
        flush();
        complete = indent === 0;
      } else if ([",", ":", ")", "."].includes(spelling)) {
        current = current.trimEnd() + spelling + ([")", "."].includes(spelling) ? "" : " ");
      } else if (spelling === "(") {
        if (["if", "return"].includes(previous?.text)) current += " ";
        current += "(";
      } else if (["=", "=>", "+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "&&", "||"].includes(spelling)) {
        current = current.trimEnd() + " " + spelling + " ";
      } else {
        if (current && !/[ (!.]$/.test(current)) current += " ";
        current += spelling;
      }
    }
    previous = part;
  }
  flush();
  return lines.join("\n") + "\n";
}

function formatPureSource(sourceText) {
  translatePureSource(sourceText);
  const parts = collectPureFormatParts(sourceText);
  const result = renderPureParts(parts);
  if (result === sourceText) return result;
  translatePureSource(result);
  const rendered = collectPureFormatParts(result);
  const unchanged = parts.length === rendered.length && parts.every((part, i) => {
    const copy = rendered[i];
    return part.kind === copy.kind && part.text === copy.text && part.inline === copy.inline &&
      (!part.text.startsWith("///") || part.inline || parts[i + 1]?.blankBefore === rendered[i + 1]?.blankBefore);
  });
  if (!unchanged || renderPureParts(rendered) !== result) {
    throw new HoldFastError("format", 1, 1, "formatting changed tokens, comments or documentation attachment");
  }
  return result;
}

function unwrapPureGroup(expr) {
  let current = expr;
  while (current.kind === "group") {
    current = current.children[0];
  }
  return current;
}

function lintPureExpression(expr, findings) {
  if (
    expr.kind === "binary" &&
    expr.value === "==" &&
    expr.children.some((child) => unwrapPureGroup(child).kind === "bool")
  ) {
    findings.push({
      code: "HOLDFAST103",
      message: "Boolean literal comparison is redundant; prefer direct Boolean logic",
      line: expr.site.line,
      column: expr.site.column,
    });
  }
  for (const child of expr.children) {
    lintPureExpression(child, findings);
  }
}

function lintPureBinding(name, findings) {
  if (name.text !== "_" && !isCamelCase(name.text)) {
    findings.push({
      code: "HOLDFAST101",
      message: `binding '${name.text}' should use camelCase`,
      line: name.site.line,
      column: name.site.column,
    });
  }
}

function lintPureBlock(block, findings) {
  for (const stmt of block.bindings) {
    lintPureBinding(stmt.name, findings);
    lintPureExpression(stmt.value, findings);
  }
  if (block.terminal.kind === "return") {
    lintPureExpression(block.terminal.value, findings);
  } else {
    lintPureExpression(block.terminal.condition, findings);
    lintPureBlock(block.terminal.thenBranch, findings);
    lintPureBlock(block.terminal.elseBranch, findings);
  }
}

function lintPureSource(sourceText) {
  const { parsed, declarationSites } = translatePureSource(sourceText);
  const findings = [];
  const lines = sourceText.split(/\r\n?|\n/);
  for (const decl of parsed.declarations) {
    const siteKey = `${decl.name.site.line}:${decl.name.site.column}`;
    const declarationSite = declarationSites.get(siteKey);
    const doc = declarationSite ? extractPureDocumentation(lines, declarationSite) : null;
    if (!isPascalCase(decl.name.text)) {
      findings.push({
        code: "HOLDFAST100",
        message: `public member '${decl.name.text}' should use PascalCase`,
        line: decl.name.site.line,
        column: decl.name.site.column,
      });
    }
    if (doc === null) {
      findings.push({
        code: "HOLDFAST102",
        message: `public member '${decl.name.text}' should have a /// documentation comment`,
        line: decl.name.site.line,
        column: decl.name.site.column,
      });
    }
    if (decl.kind === "constant") {
      lintPureExpression(decl.value, findings);
      continue;
    }
    for (const [parameterName] of decl.parameters) {
      lintPureBinding(parameterName, findings);
    }
    lintPureBlock(decl.body, findings);
  }
  findings.sort((a, b) => a.line - b.line || a.column - b.column || a.code.localeCompare(b.code));
  return findings;
}

function previewPureBindings(sourceText) {
  const tokens = tokenizePureSource(sourceText);
  const parts = [];
  const insertions = new Map();
  let start = 0;
  for (let index = 0; index < tokens.length; index += 1) {
    const token = tokens[index];
    if (
      (token.text === "Nat" || token.text === "bool") &&
      index > 0 &&
      (tokens[index - 1].text === "{" || tokens[index - 1].text === ";") &&
      index + 2 < tokens.length &&
      tokens[index + 1].kind === "word" &&
      !PURE_KEYWORDS.has(tokens[index + 1].text) &&
      !PURE_UNSUPPORTED.has(tokens[index + 1].text) &&
      tokens[index + 2].text === "="
    ) {
      parts.push(sourceText.slice(start, token.offset));
      const columns = insertions.get(token.site.line) ?? [];
      columns.push(token.site.column + columns.length * "let ".length);
      insertions.set(token.site.line, columns);
      start = token.offset;
    }
  }
  parts.push(sourceText.slice(start));
  return { candidate: parts.join("let "), insertions };
}

function possibleBindingRepair(sourceText) {
  try {
    const { candidate } = previewPureBindings(sourceText);
    if (candidate === sourceText) return null;
    parsePureModule(candidate);
    return candidate;
  } catch (error) {
    if (error instanceof HoldFastError || error instanceof RangeError) return null;
    throw error;
  }
}

function compareLspPositions(a, b) {
  if (a.line !== b.line) return a.line - b.line;
  return a.character - b.character;
}

function projectPureInspection(sourceText, facts, method, position, includeDeclaration, requestedRange) {
  const empty =
    method === "textDocument/references" ||
    method === "textDocument/documentSymbol" ||
    method === "textDocument/inlayHint"
      ? []
      : method === "textDocument/semanticTokens/full"
        ? { data: [] }
        : null;
  if (!facts || facts.status !== "ok") {
    return empty;
  }
  const positionAt = lspPositionLookup(sourceText);
  const symbols = facts.symbols.map((symbol) => {
    const start = positionAt(symbol.line, symbol.column);
    const end = positionAt(symbol.line, symbol.column + symbol.name.length);
    let typeHint = null;
    if (symbol.kind === "variable" && symbol.inferred !== false) {
      if (symbol.detail === `${symbol.name}: Nat`) typeHint = ": Nat";
      else if (symbol.detail === `${symbol.name}: bool`) typeHint = ": bool";
    }
    return {
      ...symbol,
      start,
      end,
      typeHint,
    };
  });
  const occurrences = facts.occurrences.map((occurrence) => {
    const symbol = symbols[occurrence.symbol];
    const start = positionAt(occurrence.line, occurrence.column);
    const end = positionAt(occurrence.line, occurrence.column + symbol.name.length);
    return {
      symbol: occurrence.symbol,
      start,
      end,
      declaration: occurrence.declaration,
    };
  });

  if (method === "textDocument/semanticTokens/full") {
    const data = [];
    let previousLine = 0;
    let previousCharacter = 0;
    for (const occurrence of occurrences) {
      const symbol = symbols[occurrence.symbol];
      const line = occurrence.start.line;
      const start = occurrence.start.character;
      const tokenType = symbol.kind === "function" ? 0 : symbol.kind === "parameter" ? 1 : 2;
      const modifiers = (occurrence.declaration ? 1 : 0) | (symbol.kind === "function" ? 0 : 2);
      data.push(
        line - previousLine,
        line === previousLine ? start - previousCharacter : start,
        occurrence.end.character - start,
        tokenType,
        modifiers
      );
      previousLine = line;
      previousCharacter = start;
    }
    return { data };
  }

  if (method === "textDocument/inlayHint") {
    const [first, last] = requestedRange;
    const hints = symbols
      .filter(
        (symbol) =>
          symbol.typeHint !== null &&
          compareLspPositions(first, symbol.start) <= 0 &&
          compareLspPositions(symbol.end, last) <= 0
      )
      .map((symbol) => ({
        position: { line: symbol.end.line, character: symbol.end.character },
        label: symbol.typeHint,
        kind: 1,
      }));
    for (const call of facts.calls) {
      for (const { start, end, name, hint } of call.positional) {
        if (!hint) continue;
        const point = positionAt(start.site.line, start.site.column);
        const limit = positionAt(end.site.line, end.site.column + end.text.length);
        if (compareLspPositions(first, point) <= 0 && compareLspPositions(limit, last) <= 0) {
          hints.push({ position: point, label: name + ":", kind: 2, paddingRight: true });
        }
      }
    }
    return hints.sort((a, b) => compareLspPositions(a.position, b.position));
  }

  if (method === "textDocument/documentSymbol") {
    const kinds = { function: 12, constant: 14, parameter: 13, variable: 13 };
    return symbols.map((symbol) => ({
      name: symbol.name,
      kind: kinds[symbol.kind] || 13,
      location: {
        uri: DOCUMENT_URI,
        range: { start: symbol.start, end: symbol.end },
      },
    }));
  }

  const selected = occurrences.find(
    (occurrence) =>
      position &&
      compareLspPositions(occurrence.start, position) <= 0 &&
      compareLspPositions(position, occurrence.end) < 0
  );
  if (!selected) {
    return empty;
  }
  const symbol = symbols[selected.symbol];
  if (method === "textDocument/hover") {
    const documentation = symbol.documentation ? `\n\n${symbol.documentation}` : "";
    return {
      contents: {
        kind: "plaintext",
        value: `${symbol.detail}${documentation}\nHoldFast pure prototype (unqualified)`,
      },
      range: { start: selected.start, end: selected.end },
    };
  }
  if (method === "textDocument/definition") {
    return {
      uri: DOCUMENT_URI,
      range: { start: symbol.start, end: symbol.end },
    };
  }
  return occurrences
    .filter((occurrence) => occurrence.symbol === selected.symbol && (includeDeclaration || !occurrence.declaration))
    .map((occurrence) => ({
      uri: DOCUMENT_URI,
      range: { start: occurrence.start, end: occurrence.end },
    }));
}

function oneNameEdit(left, right) {
  if (left === right || Math.abs(left.length - right.length) > 1) return false;
  if (left.length > right.length) [left, right] = [right, left];
  for (let i = 0; i < left.length; i++) {
    if (left[i] === right[i]) continue;
    if (left.length !== right.length) return left.slice(i) === right.slice(i + 1);
    return left.slice(i + 1) === right.slice(i + 1) ||
      (left[i] === right[i + 1] && left[i + 1] === right[i] && left.slice(i + 2) === right.slice(i + 2));
  }
  return true;
}

function checkedSpelling(text, error, first, last, positionAt) {
  const word = error?.unresolvedName;
  if (!word || word.length < 3) return null;
  const start = positionAt(error.line, error.column);
  const end = positionAt(error.line, error.column + word.length);
  if (compareLspPositions(first, start) < 0 || compareLspPositions(last, end) > 0) return null;
  const tokens = tokenizePureSource(text);
  const selected = tokens.find(token => token.site.line === error.line && token.site.column === error.column);
  if (selected?.text !== word) return null;
  const names = new Set(tokens.filter(token => token.kind === "word" && !PURE_KEYWORDS.has(token.text)
    && !PURE_UNSUPPORTED.has(token.text) && oneNameEdit(word, token.text)).map(token => token.text));
  if (names.size > 8) return null;
  let edit = null;
  for (const name of names) {
    try {
      const candidate = text.slice(0, selected.offset) + name + text.slice(selected.offset + word.length);
      const { facts } = translatePureSource(candidate, true);
      if (edit || !facts.occurrences.some(use => !use.declaration && use.line === error.line &&
          use.column === error.column && facts.symbols[use.symbol].name === name)) return null;
      edit = { range: { start, end }, newText: name };
    } catch (reason) {
      if (!(reason instanceof HoldFastError) || reason.kind === "limit") return null;
    }
  }
  return edit;
}

function browserActions({ text, uri, version }, facts, error, params, supported) {
  if (!params.range || params.textDocument?.uri !== uri || (params.textDocument.version !== undefined &&
      params.textDocument.version !== version)) return [];
  const { start: first, end: last } = params.range;
  if (compareLspPositions(first, last) > 0) return [];
  const positionAt = lspPositionLookup(text);
  const allows = kind => supported.includes(kind) && (!params.context?.only ||
    params.context.only.some(parent => !parent || kind === parent || kind.startsWith(parent + ".")));
  const action = (kind, title, edits) => [{ title, kind, edit: {
    documentChanges: [{ textDocument: { uri, version }, edits }],
  } }];
  if (!facts && allows("quickfix")) {
    const edit = checkedSpelling(text, error, first, last, positionAt);
    return edit ? action("quickfix", "Did you mean '" + edit.newText + "'?", [edit]) : [];
  }
  if (!facts || !allows("refactor.rewrite")) return [];
  const at = site => positionAt(site.line, site.column);
  const after = token => positionAt(token.site.line, token.site.column + token.text.length);
  let selected = null;
  for (const call of facts.calls) {
    if (compareLspPositions(at(call.site), first) <= 0 && compareLspPositions(first, after(call.closing)) < 0 &&
        compareLspPositions(last, after(call.closing)) <= 0 &&
        (!selected || call.closing.offset < selected.closing.offset)) selected = call;
  }
  if (!selected) return [];
  const edits = [];
  const parts = [];
  let cursor = 0;
  for (const { start, end, name } of selected.positional) {
    if (compareLspPositions(first, after(end)) > 0) continue;
    const point = at(start.site);
    const newText = name + ": ";
    edits.push({ range: { start: point, end: point }, newText });
    parts.push(text.slice(cursor, start.offset), newText);
    cursor = start.offset;
  }
  if (!edits.length) return [];
  parts.push(text.slice(cursor));
  try {
    translatePureSource(parts.join(""));
  } catch {
    return [];
  }
  return action("refactor.rewrite", "Add argument names", edits);
}

class BrowserLspSession {
  constructor() {
    this.document = null;
    this.cachedFacts = null;
    this.failure = null;
    this.actions = [];
  }

  handle(message) {
    const method = message.method;
    const hasId = Object.prototype.hasOwnProperty.call(message, "id");
    const id = message.id;
    const params = message.params || {};

    if (method === "initialize") {
      const capabilities = params.capabilities;
      const kinds = capabilities?.textDocument?.codeAction?.codeActionLiteralSupport?.codeActionKind?.valueSet;
      this.actions = capabilities?.workspace?.workspaceEdit?.documentChanges && Array.isArray(kinds)
        ? ["refactor.rewrite", "quickfix"].filter(kind =>
            kinds.some(parent => !parent || kind === parent || kind.startsWith(parent + ".")))
        : [];
      return [
        {
          jsonrpc: "2.0",
          id,
          result: {
            capabilities: {
              textDocumentSync: { openClose: true, change: 1 },
              hoverProvider: true,
              definitionProvider: true,
              referencesProvider: true,
              documentSymbolProvider: true,
              inlayHintProvider: true,
              ...(this.actions.length ? { codeActionProvider: { codeActionKinds: this.actions } } : {}),
              documentFormattingProvider: true,
              semanticTokensProvider: {
                legend: {
                  tokenTypes: ["function", "parameter", "variable"],
                  tokenModifiers: ["declaration", "readonly"],
                },
                full: true,
              },
            },
            serverInfo: { name: "holdfast-lsp-browser", version: "0.1.0" },
          },
        },
      ];
    }
    if (method === "initialized" || method === "exit") {
      return [];
    }
    if (method === "shutdown") {
      return hasId ? [{ jsonrpc: "2.0", id, result: null }] : [];
    }
    if (method === "textDocument/didOpen") {
      const item = params.textDocument || {};
      this.document = { uri: item.uri, version: item.version, text: item.text };
      return [this.diagnose()];
    }
    if (method === "textDocument/didChange") {
      const item = params.textDocument || {};
      const changes = params.contentChanges || [];
      if (this.document && changes.length > 0 && item.version > this.document.version) {
        this.document = { uri: item.uri, version: item.version, text: changes[0].text };
        return [this.diagnose()];
      }
      this.cachedFacts = null;
      this.failure = null;
      return [];
    }
    if (method === "textDocument/didClose") {
      const item = params.textDocument || {};
      this.document = null;
      this.cachedFacts = null;
      this.failure = null;
      return [
        {
          jsonrpc: "2.0",
          method: "textDocument/publishDiagnostics",
          params: { uri: item.uri || DOCUMENT_URI, diagnostics: [] },
        },
      ];
    }
    if (method === "textDocument/formatting") {
      if (!this.document) {
        return [{ jsonrpc: "2.0", id, error: { code: -32602, message: "Document is not open" } }];
      }
      try {
        const formatted = formatPureSource(this.document.text);
        if (formatted === this.document.text) {
          return [{ jsonrpc: "2.0", id, result: [] }];
        }
        return [
          {
            jsonrpc: "2.0",
            id,
            result: [
              {
                range: {
                  start: { line: 0, character: 0 },
                  end: endOfDocumentLspPosition(this.document.text),
                },
                newText: formatted,
              },
            ],
          },
        ];
      } catch {
        return [{ jsonrpc: "2.0", id, result: [] }];
      }
    }
    if (!this.document) {
      return [{ jsonrpc: "2.0", id, error: { code: -32602, message: "Document is not open" } }];
    }
    if (method === "textDocument/codeAction") {
      const result = browserActions(this.document, this.cachedFacts, this.failure, params, this.actions);
      return [{ jsonrpc: "2.0", id, result }];
    }
    let position = null;
    let requestedRange = null;
    if (params.position) {
      position = { line: params.position.line, character: params.position.character };
    }
    if (params.range) {
      requestedRange = [params.range.start, params.range.end];
    }
    const includeDeclaration = Boolean(params.context && params.context.includeDeclaration);
    const result = projectPureInspection(
      this.document.text,
      this.cachedFacts,
      method,
      position,
      includeDeclaration,
      requestedRange
    );
    return [{ jsonrpc: "2.0", id, result }];
  }

  diagnose() {
    this.failure = null;
    if (!this.document) {
      return {
        jsonrpc: "2.0",
        method: "textDocument/publishDiagnostics",
        params: { uri: DOCUMENT_URI, diagnostics: [] },
      };
    }
    try {
      const text = this.document.text;
      const facts = cachedBrowserCompilation?.sourceText === text ? cachedBrowserCompilation?.facts : null;
      this.cachedFacts = facts ?? translatePureSource(text, true).facts;
      return {
        jsonrpc: "2.0",
        method: "textDocument/publishDiagnostics",
        params: {
          uri: this.document.uri,
          version: this.document.version,
          diagnostics: [],
        },
      };
    } catch (err) {
      this.cachedFacts = null;
      this.failure = err;
      const line = err instanceof HoldFastError ? err.line : 1;
      const column = err instanceof HoldFastError ? err.column : 1;
      const code = err instanceof HoldFastError ? err.kind : "internal";
      const message = err instanceof HoldFastError ? err.message : String(err);
      const position = lspPositionLookup(this.document.text)(line, column);
      return {
        jsonrpc: "2.0",
        method: "textDocument/publishDiagnostics",
        params: {
          uri: this.document.uri,
          version: this.document.version,
          diagnostics: [
            {
              range: { start: position, end: position },
              severity: 1,
              source: "holdfast-lsp (unqualified)",
              code,
              message,
            },
          ],
        },
      };
    }
  }
}

export const HOLDFAST_GRAMMAR = Object.freeze({
  keywords: Object.freeze([
    "admits",
    "add",
    "alias",
    "as",
    "assert",
    "async",
    "await",
    "break",
    "by",
    "cancel",
    "canceled",
    "captures",
    "carrier",
    "coinductive",
    "commit",
    "const",
    "continue",
    "cycle",
    "decreases",
    "definition",
    "dispose",
    "distinct",
    "domain",
    "effect",
    "else",
    "ensures",
    "exists",
    "foreach",
    "forall",
    "ghost",
    "grade",
    "grows",
    "handle",
    "hardware",
    "if",
    "impl",
    "import",
    "in",
    "inductive",
    "interface",
    "internal",
    "interpret",
    "invariant",
    "is",
    "laws",
    "lemma",
    "let",
    "lifts",
    "machine",
    "match",
    "module",
    "move",
    "mul",
    "namespace",
    "next",
    "not",
    "on",
    "one",
    "open",
    "or",
    "out",
    "owned",
    "private",
    "progress",
    "proof",
    "public",
    "record",
    "ref",
    "register",
    "region",
    "rehandle",
    "requires",
    "restores",
    "resume",
    "resumes",
    "return",
    "rule",
    "schedule",
    "scope",
    "scoped",
    "shallow",
    "spawn",
    "state",
    "theorem",
    "this",
    "tracked",
    "transition",
    "type",
    "union",
    "universe",
    "using",
    "var",
    "view",
    "when",
    "where",
    "while",
    "with",
    "zero",
  ]),
  typeKeywords: Object.freeze([
    "Eq",
    "Fin",
    "Fn",
    "FnMut",
    "FnOnce",
    "Nat",
    "Option",
    "Prop",
    "Result",
    "Self",
    "Seq",
    "Slots",
    "Span",
    "String",
    "TextBuilder",
    "Type",
    "Unit",
    "Vec",
    "bool",
    "byte",
    "char",
    "i8",
    "i16",
    "i32",
    "i64",
    "int",
    "long",
    "u8",
    "u16",
    "u32",
    "u64",
    "uint",
    "ulong",
    "usize",
  ]),
  constants: Object.freeze(["true", "false"]),
  retiredKeywords: Object.freeze(["case", "effects", "null", "operation", "struct", "trait", "void"]),
  multiOperators: Object.freeze([
    "<==>",
    "==>",
    "..",
    "=>",
    "->",
    "~>",
    "|>",
    "==",
    "!=",
    "<=",
    ">=",
    "&&",
    "||",
    "+=",
    "-=",
    "*=",
    "/=",
    "%=",
    "&=",
    "|=",
    "^=",
  ]),
  singleOperators: Object.freeze([
    "=",
    "+",
    "-",
    "*",
    "/",
    "%",
    "<",
    ">",
    "!",
    "|",
    "^",
    "&",
    "~",
    "?",
    "@",
    "$",
  ]),
  brackets: Object.freeze([
    ["{", "}"],
    ["(", ")"],
    ["[", "]"],
  ]),
  delimiters: Object.freeze([",", ";", ":", ".", "'"]),
  semanticTokenTypes: Object.freeze([
    "function",
    "parameter",
    "variable",
    "type",
    "typeParameter",
  ]),
  semanticTokenModifiers: Object.freeze(["declaration", "readonly"]),
});

const HOLDFAST_GRAMMAR_KEYWORD_SET = new Set(HOLDFAST_GRAMMAR.keywords);
const HOLDFAST_GRAMMAR_TYPE_KEYWORD_SET = new Set(HOLDFAST_GRAMMAR.typeKeywords);
const HOLDFAST_GRAMMAR_CONSTANT_SET = new Set(HOLDFAST_GRAMMAR.constants);

const MATH_MULTI_SYMBOLS = [...HOLDFAST_GRAMMAR.multiOperators];
// [Supported preview arguments](language/surface-grammar.md#bindings-match-arms-and-generic-calls)
const MATH_GENERIC_FOLLOW_SYMBOLS = new Set([
  "(", ")", "]", "}", ":", ";", ",", ".", "?", "==", "!=", "|", "|>", "^", "&&", "||", "&", "[",
  "=>", "<", "<=", ">=",
]);
const MAX_MATH_GENERIC_PROBE_TOKENS = 200_000;
const MAX_MATH_GENERIC_PROBE_DEPTH = 256;

const MATH_SINGLE_SYMBOLS = new Set([
  "{",
  "}",
  "(",
  ")",
  "[",
  "]",
  ...HOLDFAST_GRAMMAR.singleOperators,
  ...HOLDFAST_GRAMMAR.delimiters,
]);

function parseRawStringLiteral(sourceText, startIndex, startLine, startColumn) {
  let quoteCount = 0;
  while (sourceText[startIndex + quoteCount] === '"') {
    quoteCount += 1;
  }
  let cursor = startIndex + quoteCount;
  if (sourceText[cursor] === "\r" && sourceText[cursor + 1] === "\n") {
    cursor += 2;
  } else if (sourceText[cursor] === "\n") {
    cursor += 1;
  } else {
    throw new HoldFastError(
      "syntax",
      startLine,
      startColumn,
      "raw string opening quotes must be followed immediately by a newline"
    );
  }
  const closingQuotes = '"'.repeat(quoteCount);
  const contentLines = [];
  let lineStart = cursor;
  let currentLine = startLine + 1;
  while (cursor <= sourceText.length) {
    if (cursor === sourceText.length) {
      throw new HoldFastError("syntax", startLine, startColumn, "unterminated raw string literal");
    }
    if (sourceText[cursor] === "\r" || sourceText[cursor] === "\n") {
      contentLines.push(sourceText.slice(lineStart, cursor));
      if (sourceText[cursor] === "\r" && sourceText[cursor + 1] === "\n") {
        cursor += 2;
      } else {
        cursor += 1;
      }
      lineStart = cursor;
      currentLine += 1;
      continue;
    }
    const rawLine = sourceText.slice(lineStart);
    const newlinePos = rawLine.search(/\r|\n/);
    const lineSlice = newlinePos >= 0 ? rawLine.slice(0, newlinePos) : rawLine;
    const trimmedLeft = lineSlice.replace(/^[ \t]+/, "");
    if (trimmedLeft.startsWith(closingQuotes)) {
      const indentPrefix = lineSlice.slice(0, lineSlice.length - trimmedLeft.length);
      const dedented = contentLines.map((cl, lineOffset) => {
        if (cl.length === 0) return "";
        if (!cl.startsWith(indentPrefix)) {
          throw new HoldFastError(
            "syntax",
            startLine + 1 + lineOffset,
            1,
            "raw string content line has less indentation than closing quotes"
          );
        }
        return cl.slice(indentPrefix.length);
      });
      const textValue = dedented.join("\n");
      if (utf8Bytes(textValue).length > 256) {
        throw new HoldFastError(
          "limit",
          startLine,
          startColumn,
          "string literal exceeds 256 UTF-8 bytes"
        );
      }
      const endIdx = lineStart + indentPrefix.length + quoteCount;
      const endCol = Array.from(indentPrefix).length + quoteCount + 1;
      return {
        value: textValue,
        endIndex: endIdx,
        endLine: currentLine,
        endCol,
      };
    }
    cursor += 1;
  }
  throw new HoldFastError("syntax", startLine, startColumn, "unterminated raw string literal");
}

function tokenizeMathSource(sourceText, { allowSemicolon = true, hole = null } = {}) {
  if (!hole) checkSourceText(sourceText);
  const tokens = [];
  let index = hole?.index ?? 0;
  let line = hole?.line ?? 1;
  let column = hole?.column ?? 1;
  let nested = 0;

  while (index < sourceText.length) {
    const ch = sourceText[index];
    if (sourceText.startsWith("::<", index)) {
      throw new HoldFastError("syntax", line, column, "write F<T> for generic application, or (F<T>) to disambiguate");
    }
    if (hole) {
      if (ch === "\r" || ch === "\n" || line !== hole.line) throw new HoldFastError("syntax", line, column, "newline in interpolation hole");
      if (!nested && (ch === "}" || ch === ":")) break;
      if ("([{".includes(ch)) nested += 1;
      if (")]}".includes(ch)) nested -= 1;
      if (nested < 0) throw new HoldFastError("syntax", line, column, "mismatched interpolation delimiter");
    }
    if (ch === " " || ch === "\t") {
      index += 1;
      column += 1;
      continue;
    }
    if (ch === "\r") {
      if (sourceText[index + 1] === "\n") index += 2;
      else index += 1;
      line += 1;
      column = 1;
      continue;
    }
    if (ch === "\n") {
      index += 1;
      line += 1;
      column = 1;
      continue;
    }
    if (sourceText.startsWith("//", index)) {
      while (index < sourceText.length && sourceText[index] !== "\r" && sourceText[index] !== "\n") {
        const cp = sourceText.codePointAt(index);
        index += cp > 0xffff ? 2 : 1;
        column += 1;
      }
      continue;
    }
    if (sourceText.startsWith("/*", index)) {
      let depth = 1;
      index += 2;
      column += 2;
      while (depth > 0 && index < sourceText.length) {
        if (sourceText.startsWith("/*", index)) {
          depth += 1;
          index += 2;
          column += 2;
        } else if (sourceText.startsWith("*/", index)) {
          depth -= 1;
          index += 2;
          column += 2;
        } else if (sourceText[index] === "\r") {
          if (sourceText[index + 1] === "\n") index += 2;
          else index += 1;
          line += 1;
          column = 1;
        } else if (sourceText[index] === "\n") {
          index += 1;
          line += 1;
          column = 1;
        } else {
          const cp = sourceText.codePointAt(index);
          index += cp > 0xffff ? 2 : 1;
          column += 1;
        }
      }
      if (depth > 0) {
        throw new HoldFastError("syntax", line, column, "unterminated block comment");
      }
      continue;
    }
    if (sourceText.startsWith('$"', index)) {
      const startSite = { line, column };
      const format = readFormatTemplate(sourceText, index, line, column, (hole?.depth ?? 0) + 1);
      tokens.push({ kind: "format", text: sourceText.slice(index, format.end), segments: format.segments, site: startSite });
      index = format.end;
      column = format.column;
      continue;
    }
    if (sourceText.startsWith('"""', index)) {
      const startSite = { line, column };
      const rawRes = parseRawStringLiteral(sourceText, index, line, column);
      tokens.push({ kind: "string", text: rawRes.value, site: startSite });
      index = rawRes.endIndex;
      line = rawRes.endLine;
      column = rawRes.endCol;
      continue;
    }
    if (ch === '"') {
      const startSite = { line, column };
      index += 1;
      column += 1;
      let stringValue = "";
      while (index < sourceText.length && sourceText[index] !== '"') {
        if (sourceText[index] === "\r" || sourceText[index] === "\n") {
          throw new HoldFastError("syntax", startSite.line, startSite.column, "unterminated string literal");
        }
        if (sourceText[index] === "\\") {
          const escape = mathEscape(sourceText, index, line, column);
          stringValue += escape.value;
          column += escape.end - index;
          index = escape.end;
          continue;
        }
        const cp = sourceText.codePointAt(index);
        const step = cp > 0xffff ? 2 : 1;
        stringValue += sourceText.slice(index, index + step);
        index += step;
        column += 1;
      }
      if (sourceText[index] !== '"') {
        throw new HoldFastError("syntax", startSite.line, startSite.column, "unterminated string literal");
      }
      index += 1;
      column += 1;
      if (utf8Bytes(stringValue).length > 256) {
        throw new HoldFastError(
          "limit",
          startSite.line,
          startSite.column,
          "string literal exceeds 256 UTF-8 bytes"
        );
      }
      tokens.push({ kind: "string", text: stringValue, site: startSite });
      continue;
    }
    let matchedMulti = null;
    for (const sym of MATH_MULTI_SYMBOLS) {
      if (sourceText.startsWith(sym, index)) {
        matchedMulti = sym;
        break;
      }
    }
    if (matchedMulti) {
      tokens.push({ kind: "symbol", text: matchedMulti, site: { line, column } });
      index += matchedMulti.length;
      column += matchedMulti.length;
      continue;
    }
    if (MATH_SINGLE_SYMBOLS.has(ch)) {
      if (!allowSemicolon && ch === ";") {
        throw new HoldFastError("syntax", line, column, "unexpected ';'");
      }
      tokens.push({ kind: "symbol", text: ch, site: { line, column } });
      index += 1;
      column += 1;
      continue;
    }
    const rest = sourceText.slice(index);
    const numMatch =
      /^(?:0[xX][0-9A-Fa-f](?:_?[0-9A-Fa-f])*|0[bB][01](?:_?[01])*|[0-9](?:_?[0-9])*)/.exec(
        rest
      );
    if (numMatch) {
      const rawNum = numMatch[0];
      const suffixRest = rest.slice(rawNum.length);
      const suffixMatch = /^(?:u8|u16|u32|u64|usize|byte|i8|i16|i32|i64)?/.exec(suffixRest);
      const suffix = suffixMatch ? suffixMatch[0] : "";
      const after = rest[rawNum.length + suffix.length] || "";
      if (/[A-Za-z0-9_]/.test(after)) {
        throw new HoldFastError("syntax", line, column, "invalid numeric literal");
      }
      const digits = rawNum.replace(/^0[xXbB]/, "").replace(/_/g, "");
      if (digits.length > MAX_LITERAL_DIGITS) {
        throw new HoldFastError(
          "limit",
          line,
          column,
          `integer literal exceeds ${MAX_LITERAL_DIGITS} digits`
        );
      }
      tokens.push({ kind: "nat", text: rawNum, suffix, site: { line, column } });
      const totalLen = rawNum.length + suffix.length;
      index += totalLen;
      column += totalLen;
      continue;
    }
    const wordMatch = /^[A-Za-z_][A-Za-z0-9_]*/.exec(rest);
    if (wordMatch) {
      const word = wordMatch[0];
      if (word === "effects") {
        throw new HoldFastError("syntax", line, column,
          "use 'effect' for named sets and confinement blocks, or '~>' for a signature bound");
      }
      tokens.push({ kind: "word", text: word, site: { line, column } });
      index += word.length;
      column += word.length;
      continue;
    }
    throw new HoldFastError("syntax", line, column, `unexpected character '${ch}'`);
  }
  const follower = hole ? sourceText[index] : allowSemicolon ? undefined : ";";
  tokens.push({ kind: "eof", text: "<eof>", site: { line, column }, offset: index, follower });
  return tokens;
}

function parseMathBigInt(text) {
  const cleaned = String(text).replace(/_/g, "");
  return BigInt(cleaned);
}

class MathParser {
  constructor(tokens) {
    this.tokens = tokens;
    this.index = 0;
    this.genericTypeBinders = [];
    this.declarations = [];
    this.genericProbeDepth = 0;
    this.genericProbeTokens = 0;
  }

  get current() {
    return this.tokens[this.index];
  }

  peek(offset = 1) {
    return this.tokens[Math.min(this.index + offset, this.tokens.length - 1)];
  }

  advance() {
    const tok = this.current;
    if (this.genericProbeDepth && ++this.genericProbeTokens > MAX_MATH_GENERIC_PROBE_TOKENS) {
      throw new HoldFastError("limit", tok.site.line, tok.site.column, "generic-application probes exceed 200000 inspected tokens");
    }
    this.index = Math.min(this.index + 1, this.tokens.length - 1);
    return tok;
  }

  match(kind, text = null) {
    if (this.current.kind === kind && (text === null || this.current.text === text)) {
      return this.advance();
    }
    return null;
  }

  expect(kind, text = null, label = null) {
    const tok = this.match(kind, text);
    if (!tok) {
      const desc = label || (text ? `'${text}'` : kind);
      throw new HoldFastError(
        "syntax",
        this.current.site.line,
        this.current.site.column,
        `expected ${desc}, found '${this.current.text}'`
      );
    }
    return tok;
  }

  parseDottedName(role = "identifier") {
    const first = this.expect("word", null, role);
    const parts = [first.text];
    while (this.match("symbol", ".")) {
      parts.push(this.expect("word", null, role).text);
    }
    return { text: parts.join("."), site: first.site };
  }

  parseGenericParameters() {
    if (!this.match("symbol", "<")) return [];
    const params = [];
    if (!this.match("symbol", ">")) {
      while (true) {
        let mode = "type";
        let valueType = null;
        if (this.current.kind === "word" && (this.current.text === "ghost" || this.current.text === "const")) {
          mode = this.advance().text;
          valueType = this.parseType();
        } else if (this.current.kind === "word" && this.current.text === "region") {
          mode = "region";
          this.advance();
          this.match("symbol", "'");
        } else if (
          this.current.kind === "word" &&
          this.peek().kind === "word" &&
          this.peek().text !== "where"
        ) {
          mode = "value";
          valueType = this.parseType();
        }
        const nameTok = this.expect("word", null, "generic parameter name");
        if (mode === "type") {
          this.genericTypeBinders.push({ text: nameTok.text, site: nameTok.site });
        }
        params.push({ mode, valueType, name: nameTok.text, site: nameTok.site });
        if (this.match("symbol", ">")) break;
        this.expect("symbol", ",");
        if (this.match("symbol", ">")) break;
      }
    }
    return params;
  }

  parseGroupOrTuple(kind, site, parseItem) {
    const first = parseItem();
    if (this.match("symbol", ")")) return first;
    this.expect("symbol", ",");
    const items = [first, parseItem()];
    let trailingComma = null;
    while (!this.match("symbol", ")")) {
      const comma = this.expect("symbol", ",");
      if (this.match("symbol", ")")) {
        trailingComma = comma.site;
        break;
      }
      items.push(parseItem());
    }
    if (kind === "tuple_pat") {
      const close = this.tokens[this.index - 1].site;
      if (site.line === close.line && trailingComma) {
        throw new HoldFastError("syntax", trailingComma.line, trailingComma.column,
          "single-line tuple patterns cannot have a trailing comma");
      }
      if (site.line !== close.line && !trailingComma) {
        throw new HoldFastError("syntax", close.line, close.column,
          "multiline tuple patterns require a trailing comma");
      }
    }
    return { kind, items, site };
  }

  parseType(depth = 0) {
    const site = this.current.site;
    if (this.genericProbeDepth && depth + this.genericProbeDepth > MAX_MATH_GENERIC_PROBE_DEPTH) {
      throw new HoldFastError("limit", site.line, site.column, "generic-argument type nesting exceeds 256");
    }
    if (this.current.kind === "word" && ["in", "ref", "out", "owned", "ghost", "tracked"].includes(this.current.text)) {
      const mode = this.advance().text;
      if (this.match("symbol", "<")) {
        this.match("symbol", "'");
        this.parseDottedName("region");
        this.expect("symbol", ">");
      }
      const inner = this.parseType(depth + 1);
      return { kind: "mode_type", mode, inner, site };
    }
    if (this.current.kind === "word" && (this.current.text === "Fn" || this.current.text === "FnMut" || this.current.text === "FnOnce")) {
      const fnKind = this.advance().text;
      this.expect("symbol", "(");
      const params = [];
      if (!this.match("symbol", ")")) {
        while (true) {
          const parameterType = this.parseType(depth + 1);
          let parameterName = null;
          let parameterSite = null;
          if (this.current.kind === "word") {
            const parameterToken = this.advance();
            parameterName = parameterToken.text;
            parameterSite = parameterToken.site;
          }
          params.push({ type: parameterType, name: parameterName, site: parameterSite });
          if (this.match("symbol", ")")) break;
          this.expect("symbol", ",");
          if (this.match("symbol", ")")) break;
        }
      }
      if (this.match("symbol", "->") || (this.match("symbol", "-") && this.match("symbol", ">"))) {
        const result = this.parseType(depth + 1);
        if (this.current.text === "~>") {
          const marker = this.current.site;
          throw new HoldFastError("unsupported", marker.line, marker.column,
            "callable effect rows require the native compiler");
        }
        return { kind: "fn_type", fnKind, params, result, site };
      }
      return { kind: "fn_type", fnKind, params, result: { kind: "named_type", name: "Unit", args: [], site }, site };
    }
    if (this.match("symbol", "(")) {
      return this.parseGroupOrTuple("tuple_type", site, () => this.parseType(depth + 1));
    }
    const nameTok = this.expect("word", null, "type name");
    let name = nameTok.text;
    while (this.match("symbol", ".")) {
      name = `${name}.${this.expect("word", null, "type member").text}`;
    }
    const args = [];
    if (this.match("symbol", "<")) {
      if (!this.match("symbol", ">")) {
        while (true) {
          if (this.match("symbol", "'")) {
            const reg = this.parseDottedName("region");
            args.push({ kind: "region_arg", name: reg.text, site: reg.site });
          } else if (this.current.kind === "nat") {
            const natTok = this.advance();
            args.push({ kind: "nat_index", value: parseMathBigInt(natTok.text), site: natTok.site });
          } else if (
            this.current.kind === "word" &&
            this.peek().text === "("
          ) {
            const expr = this.parsePostfix();
            args.push({ kind: "expr_index", expr, site: expr.site });
          } else {
            const tArg = this.parseType(depth + 1);
            args.push(tArg);
          }
          if (this.match("symbol", ">")) break;
          this.expect("symbol", ",");
          if (this.match("symbol", ">")) break;
        }
      }
    }
    return { kind: "named_type", name, args, site };
  }

  parseParameters() {
    this.expect("symbol", "(");
    const params = [];
    if (!this.match("symbol", ")")) {
      while (true) {
        let mode = "value";
        if (
          this.current.kind === "word" &&
          ["const", "ghost", "tracked", "in", "ref", "out", "owned"].includes(this.current.text)
        ) {
          mode = this.advance().text;
        }
        if (this.current.kind === "word" && this.current.text === "this") {
          const thisTok = this.advance();
          params.push({
            mode,
            type: { kind: "named_type", name: "Self", args: [], site: thisTok.site },
            name: "this",
            site: thisTok.site,
          });
        } else {
          const parameterType = this.parseType();
          const parameterName = this.expect("word", null, "parameter name");
          params.push({ mode, type: parameterType, name: parameterName.text, site: parameterName.site });
        }
        if (this.match("symbol", ")")) break;
        this.expect("symbol", ",");
        if (this.match("symbol", ")")) break;
      }
    }
    return params;
  }

  parsePattern() {
    const tok = this.current;
    if (tok.kind === "word" && tok.text === "_") {
      this.advance();
      return { kind: "wildcard", site: tok.site };
    }
    if (tok.kind === "nat") {
      this.advance();
      return { kind: "nat_pat", value: parseMathBigInt(tok.text), site: tok.site };
    }
    if (tok.kind === "word" && (tok.text === "true" || tok.text === "false")) {
      this.advance();
      return { kind: "bool_pat", value: tok.text === "true", site: tok.site };
    }
    if (this.match("symbol", "(")) {
      if (this.match("symbol", ")")) return { kind: "unit_pat", site: tok.site };
      return this.parseGroupOrTuple("tuple_pat", tok.site, () => this.parsePattern());
    }
    const nameTok = this.expect("word", null, "pattern");
    const isCtor = /^[A-Z]/.test(nameTok.text);
    if (this.match("symbol", "(")) {
      if (!isCtor) throw new HoldFastError("syntax", nameTok.site.line, nameTok.site.column, "constructor pattern requires an uppercase initial");
      const args = [];
      if (this.current.text === ")") {
        throw new HoldFastError("syntax", nameTok.site.line, nameTok.site.column, "a nullary constructor pattern is written without parentheses");
      }
      while (true) {
        let label = null;
        let labelSite = null;
        if (this.current.kind === "word" && this.peek().text === ":") {
          const lTok = this.advance();
          label = lTok.text;
          labelSite = lTok.site;
          this.expect("symbol", ":");
        }
        const pat = this.parsePattern();
        args.push({ label, labelSite, pattern: pat });
        if (this.match("symbol", ")")) break;
        this.expect("symbol", ",");
        if (this.match("symbol", ")")) break;
      }
      return { kind: "ctor_pat", name: nameTok.text, args, site: nameTok.site };
    }
    if (isCtor) {
      return { kind: "ctor_pat", name: nameTok.text, args: [], site: nameTok.site };
    }
    return { kind: "var_pat", name: nameTok.text, site: nameTok.site };
  }

  parseArmPattern(arms) {
    const pattern = this.parsePattern();
    const covers = (left, right) => {
      if (left.kind === "var_pat" || left.kind === "wildcard") return true;
      if (left.kind !== right.kind) return false;
      if (left.kind === "ctor_pat") {
        return left.name === right.name && left.args.length === right.args.length &&
          left.args.every((arg, index) => covers(arg.pattern, right.args[index].pattern));
      }
      if (left.kind === "tuple_pat") {
        return left.items.length === right.items.length && left.items.every((item, index) => covers(item, right.items[index]));
      }
      return left.value === right.value;
    };
    const earlier = arms.find(({ pattern: prior }) => covers(prior, pattern))?.pattern;
    if (earlier) {
      const why = earlier.kind === "var_pat" ? `pattern '${earlier.name}' binds every value` : "pattern covers this case";
      throw new HoldFastError("type", pattern.site.line, pattern.site.column, `unreachable match arm: earlier ${why}`);
    }
    return pattern;
  }

  parseProofBlock(postconditions = []) {
    const site = this.expect("word", "proof").site;
    const steps = [];
    this.parseProofSteps(steps);
    if (!steps.length && (postconditions.length !== 1 || postconditions[0].role !== "ensures")) {
      const kind = postconditions.length > 1 ? "type" : "syntax";
      throw new HoldFastError(kind, site.line, site.column, "proof {} requires exactly one ensures clause");
    }
    return { kind: "proof", steps, site };
  }

  parseProofSteps(steps) {
    this.expect("symbol", "{");
    while (!this.match("symbol", "}")) {
      if (this.match("word", "calc")) {
        this.parseCalculation(steps);
      } else {
        const site = this.expect("word", "assert").site;
        const prop = this.parseExpression();
        this.parseAssertionTail(steps);
        steps.push({ kind: "assert", prop, site });
      }
    }
  }

  parseCalculation(steps) {
    this.expect("symbol", "{");
    let left = this.parseRange();
    this.expect("symbol", ";");
    let direction = null;
    do {
      const { kind, text: op, site } = this.current;
      if (kind !== "symbol" || !PURE_COMPARISON_OPERATORS.has(op) || op === "!=") {
        throw new HoldFastError("syntax", site.line, site.column, "expected a calculation step");
      }
      if (op !== "==") {
        if (direction && direction !== op[0]) {
          throw new HoldFastError("syntax", site.line, site.column, "calculation changes direction");
        }
        direction = op[0];
      }
      this.advance();
      const right = this.parseRange();
      this.parseAssertionTail(steps);
      steps.push({ kind: "assert", prop: { kind: "binary", op, left, right, site }, site });
      left = right;
    } while (!this.match("symbol", "}"));
  }

  parseAssertionTail(steps) {
    if (this.match("word", "by")) {
      if (this.current.text === "{") {
        if (this.peek().text === "}") {
          const { line, column } = this.current.site;
          throw new HoldFastError("type", line, column, "empty justification block");
        }
        this.parseProofSteps(steps);
        return;
      }
      this.parseExpression();
    }
    this.expect("symbol", ";");
  }

  skipBalancedBraces() {
    this.expect("symbol", "{");
    let depth = 1;
    while (depth > 0 && this.current.kind !== "eof") {
      if (this.current.text === "{") depth += 1;
      else if (this.current.text === "}") depth -= 1;
      this.advance();
    }
  }

  parseContractClauses() {
    const requires = [];
    const ensures = [];
    let decreases = null;
    while (
      (this.current.kind === "symbol" && this.current.text === "~>") ||
      (this.current.kind === "word" &&
        ["where", "requires", "ensures", "restores", "decreases"].includes(this.current.text))
    ) {
      const kw = this.advance();
      if (kw.text === "where") {
        this.expect("word", null, "constrained type parameter");
        this.expect("symbol", ":");
        throw new HoldFastError("unsupported", kw.site.line, kw.site.column,
          "interface constraints require the native compiler");
      } else if (kw.text === "~>") {
        do {
          this.parseImplication();
          while (this.match("symbol", "|")) this.parseImplication();
        } while (this.match("symbol", ","));
      } else if (kw.text === "decreases") {
        decreases = this.parseExpression();
      } else {
        const start = this.index - 1;
        const expr = this.parseExpression();
        const text = this.tokens.slice(start, this.index)
          .map(token => token.kind === "string" ? JSON.stringify(token.text) : token.text + (token.suffix || ""))
          .join(" ");
        const clauses = kw.text === "requires" ? requires : ensures;
        clauses.push({ role: kw.text, expr, site: kw.site, text });
      }
    }
    return { requires, ensures, decreases };
  }

  parseModule() {
    this.expect("word", "module");
    const modName = this.parseDottedName("module name");
    this.expect("symbol", ";");
    const declarations = this.parseDeclarations();
    return {
      name: modName.text,
      site: modName.site,
      declarations,
      genericTypeBinders: this.genericTypeBinders,
    };
  }

  parseDeclarations() {
    const declarations = this.declarations;
    while (this.current.kind !== "eof") {
      if (this.match("word", "import")) {
        const impName = this.parseDottedName("imported module");
        throw new HoldFastError("unsupported", impName.site.line, impName.site.column,
          `import '${impName.text}' requires native module resolution`);
      }
      let visibility = "public";
      if (
        this.current.kind === "word" &&
        ["public", "private", "internal"].includes(this.current.text)
      ) {
        visibility = this.advance().text;
      } else {
        throw new HoldFastError(
          "syntax",
          this.current.site.line,
          this.current.site.column,
          `expected 'public' or 'private' declaration, found '${this.current.text}'`
        );
      }
      if (this.current.kind === "word" && this.current.text === "effect") {
        throw new HoldFastError("unsupported", this.current.site.line, this.current.site.column,
          "effect declarations require the native compiler");
      }
      if (this.match("word", "alias") || this.match("word", "type")) {
        const nameTok = this.expect("word", null, "type alias name");
        const generics = this.parseGenericParameters();
        const targetType = this.match("symbol", "=") ? this.parseType() : null;
        this.expect("symbol", ";");
        declarations.push({
          kind: "alias",
          visibility,
          name: nameTok.text,
          generics,
          targetType,
          site: nameTok.site,
        });
        continue;
      }
      if (this.match("word", "record")) {
        const nameTok = this.expect("word", null, "record name");
        const generics = this.parseGenericParameters();
        const fields = this.current.kind === "symbol" && this.current.text === "(" ? this.parseParameters() : [];
        const invariants = [];
        while (this.match("word", "invariant")) {
          const invName = this.expect("word", null, "invariant name");
          this.expect("symbol", ":");
          const invExpr = this.parseExpression();
          invariants.push({ name: invName.text, expr: invExpr, site: invName.site });
        }
        const properties = [];
        if (this.match("symbol", "{")) {
          while (this.current.kind !== "eof" && !this.match("symbol", "}")) {
            if (["public", "private", "internal"].includes(this.current.text)) {
              this.advance();
            }
            const propType = this.parseType();
            const propName = this.expect("word", null, "property name");
            this.expect("symbol", "=>");
            const propExpr = this.parseExpression();
            this.expect("symbol", ";");
            properties.push({
              name: propName.text,
              type: propType,
              expr: propExpr,
              site: propName.site,
            });
          }
        } else {
          this.expect("symbol", ";");
        }
        declarations.push({
          kind: "record",
          visibility,
          name: nameTok.text,
          generics,
          fields,
          invariants,
          properties,
          site: nameTok.site,
        });
        continue;
      }
      if (
        this.match("word", "union") ||
        this.match("word", "inductive") ||
        this.match("word", "coinductive")
      ) {
        const nameTok = this.expect("word", null, "union name");
        const generics = this.parseGenericParameters();
        this.expect("symbol", "{");
        const cases = [];
        while (this.current.kind !== "eof" && !this.match("symbol", "}")) {
          const caseName = this.expect("word", null, "union case");
          if (!/^[A-Z]/.test(caseName.text)) {
            throw new HoldFastError("syntax", caseName.site.line, caseName.site.column, "constructor declaration requires an uppercase initial");
          }
          let caseFields = [];
          if (this.current.kind === "symbol" && this.current.text === "(") {
            if (this.tokens[this.index + 1]?.kind === "symbol" && this.tokens[this.index + 1]?.text === ")") {
              throw new HoldFastError(
                "syntax",
                this.current.site.line,
                this.current.site.column,
                "nullary constructor declaration omits '()' (write 'Name;')"
              );
            }
            caseFields = this.parseParameters();
          }
          this.expect("symbol", ";");
          cases.push({ name: caseName.text, fields: caseFields, site: caseName.site });
        }
        declarations.push({
          kind: "union",
          visibility,
          name: nameTok.text,
          generics,
          cases,
          site: nameTok.site,
        });
        continue;
      }
      if (this.match("word", "interface") || this.match("word", "impl")) {
        const kw = this.tokens[this.index - 1];
        const genericsBefore = this.parseGenericParameters();
        let name = kw.text;
        let site = kw.site;
        let genericsAfter = [];
        if (this.current.kind === "word") {
          const nameTok = this.parseDottedName("declaration name");
          name = nameTok.text;
          site = nameTok.site;
          genericsAfter = this.parseGenericParameters();
        }
        this.skipBalancedBraces();
        declarations.push({
          kind: kw.text,
          visibility,
          name,
          generics: [...genericsBefore, ...genericsAfter],
          site,
        });
        continue;
      }
      if (this.match("word", "theorem") || this.match("word", "lemma")) {
        const role = this.tokens[this.index - 1].text;
        const nameTok = this.expect("word", null, `${role} name`);
        const generics = this.parseGenericParameters();
        const parameters = this.parseParameters();
        const contracts = this.parseContractClauses();
        const proof = this.current.text === "proof" ? this.parseProofBlock(contracts.ensures) : null;
        declarations.push({
          kind: "lemma",
          role,
          visibility,
          name: nameTok.text,
          generics,
          parameters,
          contracts,
          proof,
          site: nameTok.site,
        });
        continue;
      }
      const isConst = Boolean(this.match("word", "const"));
      const isDefinition = Boolean(this.match("word", "definition"));
      const returnType = this.parseType();
      const nameTok = this.expect("word", null, "declaration name");
      if (isConst && this.match("symbol", "=")) {
        const value = this.parseExpression();
        this.expect("symbol", ";");
        declarations.push({
          kind: "constant",
          visibility,
          name: nameTok.text,
          valueType: returnType,
          value,
          site: nameTok.site,
        });
        continue;
      }
      const generics = this.parseGenericParameters();
      const isProperty = generics.length === 0 && this.current.text === "=>";
      const parameters = isProperty ? [] : this.parseParameters();
      const contracts = isProperty
        ? { requires: [], ensures: [], decreases: null }
        : this.parseContractClauses();
      const proof = !isProperty && this.current.text === "proof" ? this.parseProofBlock() : null;
      let body = null;
      if (this.match("symbol", "=>")) {
        const expr = this.parseExpression();
        this.expect("symbol", ";");
        body = { kind: "expr_body", expr, site: expr.site };
      } else if (this.current.text === "{") {
        body = this.parseBlock();
      } else {
        this.expect("symbol", ";");
      }
      declarations.push({
        kind: isDefinition ? "definition" : "function",
        visibility,
        isConst,
        isProperty,
        name: nameTok.text,
        generics,
        parameters,
        returnType,
        contracts,
        proof,
        body,
        site: nameTok.site,
      });
    }
    return declarations;
  }

  parseBlock() {
    const site = this.expect("symbol", "{").site;
    const statements = [];
    while (this.current.kind !== "eof" && !this.match("symbol", "}")) {
      statements.push(this.parseStatement());
    }
    return { kind: "block", statements, site };
  }

  parseStatement() {
    const tok = this.current;
    if (tok.kind === "word" && tok.text === "effect") {
      throw new HoldFastError("unsupported", tok.site.line, tok.site.column,
        "effect confinement requires the native compiler");
    }
    if (this.match("word", "return")) {
      if (this.match("symbol", ";")) {
        return { kind: "return", value: { kind: "unit", site: tok.site }, site: tok.site };
      }
      const value = this.parseExpression();
      this.expect("symbol", ";");
      return { kind: "return", value, site: tok.site };
    }
    if (this.match("word", "if")) {
      this.expect("symbol", "(");
      const condition = this.parseExpression();
      this.expect("symbol", ")");
      const thenBranch = this.parseBlock();
      let elseBranch = null;
      if (this.match("word", "else")) {
        elseBranch = this.current.text === "if" ? { kind: "block", statements: [this.parseStatement()], site: this.current.site } : this.parseBlock();
      }
      return { kind: "if_stmt", condition, thenBranch, elseBranch, site: tok.site };
    }
    if (this.match("word", "match")) {
      this.expect("symbol", "(");
      const scrutinee = this.parseExpression();
      this.expect("symbol", ")");
      this.expect("symbol", "{");
      const arms = [];
      while (this.current.kind !== "eof" && !this.match("symbol", "}")) {
        const pattern = this.parseArmPattern(arms);
        this.expect("symbol", "=>");
        const armBody = this.current.text === "{" ? this.parseBlock() : { kind: "expr_body", expr: this.parseExpression(), site: this.current.site };
        this.match("symbol", ",");
        arms.push({ pattern, body: armBody });
      }
      this.match("symbol", ";");
      return { kind: "match_stmt", scrutinee, arms, site: tok.site };
    }
    if (this.match("word", "foreach")) {
      this.expect("symbol", "(");
      const mode = this.current;
      if (this.match("word", "ref")) {
        throw new HoldFastError("unsupported", mode.site.line, mode.site.column,
          "exclusive element loans require the native compiler");
      }
      if (!this.match("word", "in")) this.expect("word", "let");
      const binder = this.expect("word", null, "loop variable");
      let index = null;
      if (this.match("symbol", ",")) {
        this.expect("word", "let");
        index = this.expect("word", null, "collection index");
        if (index.text === binder.text) {
          throw new HoldFastError("name", index.site.line, index.site.column, "duplicate collection index");
        }
      }
      this.expect("word", "in");
      const rangeExpr = this.parseExpression();
      this.expect("symbol", ")");
      if (rangeExpr.kind === "range" && (index || mode.text !== "let")) {
        const site = index?.site ?? mode.site;
        throw new HoldFastError("type", site.line, site.column, "range iteration takes one let binding");
      }
      const invariants = [];
      while (this.match("word", "invariant")) {
        invariants.push(this.parseExpression());
      }
      const body = this.parseBlock();
      return {
        kind: "foreach_stmt",
        binder,
        index,
        range: rangeExpr,
        invariants,
        body,
        site: tok.site,
      };
    }
    if (this.match("word", "while")) {
      this.expect("symbol", "(");
      const condition = this.parseExpression();
      this.expect("symbol", ")");
      const invariants = [];
      const decreases = [];
      for (;;) {
        if (this.match("word", "invariant")) {
          invariants.push(this.parseExpression());
        } else if (this.match("word", "decreases")) {
          decreases.push(this.parseExpression());
        } else {
          break;
        }
      }
      const body = this.parseBlock();
      return { kind: "while_stmt", condition, invariants, decreases, body, site: tok.site };
    }
    if (this.match("word", "open")) {
      if (this.match("symbol", "(")) {
        while (this.current.kind !== "eof" && !this.match("symbol", ")")) {
          this.advance();
        }
      }
      if (this.match("word", "lifts")) {
        while (this.current.kind !== "eof" && this.current.text !== "{") {
          this.advance();
        }
      }
      const body = this.parseBlock();
      return { kind: "open_stmt", body, site: tok.site };
    }
    if (
      this.current.kind === "word" &&
      ["let", "var", "const"].includes(this.current.text)
    ) {
      const kw = this.advance();
      const savedIdx = this.index;
      const constructorPattern = this.current.kind === "word" && /^[A-Z]/.test(this.current.text) &&
        (this.peek().text === "(" || this.peek().text === "=");
      if ((kw.text === "let" && constructorPattern) ||
          (kw.text !== "const" && this.parenthesizedBefore("="))) {
        const pattern = this.parsePattern();
        if (this.match("symbol", "=")) {
          if (kw.text === "var") {
            throw new HoldFastError("unsupported", kw.site.line, kw.site.column,
              "mutable destructuring requires the native compiler");
          }
          const value = this.parseExpression();
          let elseBlock = null;
          if (this.match("word", "else")) {
            elseBlock = this.parseBlock();
          }
          this.match("symbol", ";");
          return {
            kind: "let_pattern",
            pattern,
            value,
            elseBlock,
            site: kw.site,
          };
        }
        this.index = savedIdx;
      }
      let annotation = null;
      if (this.current.kind === "word" && this.current.text === "_") {
        this.advance();
        this.expect("symbol", "=");
        const value = this.parseExpression();
        this.expect("symbol", ";");
        return { kind: "local", role: kw.text, annotation: null, name: "_", value, site: kw.site };
      }
      if (this.current.text === "(" ||
          (this.current.kind === "word" && (this.peek().kind === "word" || this.peek().text === "<"))) {
        annotation = this.parseType();
      }
      const nameTok = this.expect("word", null, "local variable name");
      this.expect("symbol", "=");
      const value = this.parseExpression();
      this.expect("symbol", ";");
      return {
        kind: "local",
        role: kw.text,
        annotation,
        name: nameTok.text,
        nameSite: nameTok.site,
        value,
        site: kw.site,
      };
    }
    if (
      this.current.kind === "word" &&
      !HOLDFAST_GRAMMAR_KEYWORD_SET.has(this.current.text) &&
      this.peek().kind === "word" &&
      this.peek(2).text === "="
    ) {
      throw new HoldFastError(
        "syntax",
        this.current.site.line,
        this.current.site.column,
        TYPED_LOCAL_DIAGNOSTIC
      );
    }
    const lhs = this.parseExpression();
    if (this.current.kind === "symbol" && ["&=", "|=", "^="].includes(this.current.text)) {
      const op = this.current;
      throw new HoldFastError("unsupported", op.site.line, op.site.column,
        "bitwise assignments on fixed-width integers require the native compiler");
    }
    if (
      this.current.kind === "symbol" &&
      ["=", "+=", "-="].includes(this.current.text)
    ) {
      const op = this.advance();
      const rhs = this.parseExpression();
      this.expect("symbol", ";");
      return { kind: "assign", op: op.text, target: lhs, value: rhs, site: op.site };
    }
    this.expect("symbol", ";");
    return { kind: "expr_stmt", expr: lhs, site: lhs.site };
  }

  parseExpression() {
    const tok = this.current;
    if (this.match("word", "if")) {
      this.expect("symbol", "(");
      const condition = this.parseExpression();
      this.expect("symbol", ")");
      const thenExpr = this.parseExpression();
      this.expect("word", "else");
      const elseExpr = this.parseExpression();
      return { kind: "if_expr", condition, thenExpr, elseExpr, site: tok.site };
    }
    if (this.match("word", "forall") || this.match("word", "exists")) {
      const qKind = tok.text;
      const params = this.parseParameters();
      const guard = this.match("word", "when") ? this.parseImplication() : null;
      this.expect("symbol", "=>");
      const body = this.parseExpression();
      return { kind: "quantifier", qKind, params, guard, body, site: tok.site };
    }
    if (this.isLambdaStart()) {
      return this.parseLambda();
    }
    return this.parseImplication();
  }

  isLambdaStart() {
    return (this.current.kind === "word" && this.peek().text === "=>") || this.parenthesizedBefore("=>");
  }

  parenthesizedBefore(symbol) {
    if (this.current.text !== "(") return false;
    let depth = 0;
    for (let i = this.index; i < this.tokens.length; i += 1) {
      if (this.tokens[i].kind !== "symbol") continue;
      if (this.tokens[i].text === "(") depth += 1;
      else if (this.tokens[i].text === ")") {
        depth -= 1;
        if (depth === 0) {
          return this.tokens[i + 1]?.text === symbol;
        }
      }
    }
    return false;
  }

  parseLambda() {
    const site = this.current.site;
    if (this.current.kind === "word") {
      const parameterName = this.advance();
      this.expect("symbol", "=>");
      const body = this.parseExpression();
      return {
        kind: "lambda",
        params: [{ mode: "value", type: null, name: parameterName.text, site: parameterName.site }],
        body,
        site,
      };
    }
    const params = this.parseParameters();
    this.expect("symbol", "=>");
    const body = this.parseExpression();
    return { kind: "lambda", params, body, site };
  }

  parseImplication() {
    let left = this.parseDisjunction();
    if (
      this.current.kind === "symbol" &&
      (this.current.text === "==>" || this.current.text === "<==>")
    ) {
      const op = this.advance();
      const right = this.parseImplication();
      return { kind: "binary", op: op.text, left, right, site: op.site };
    }
    return left;
  }

  parseDisjunction() {
    let left = this.parseConjunction();
    while (this.current.kind === "symbol" && this.current.text === "||") {
      const op = this.advance();
      left = { kind: "binary", op: op.text, left, right: this.parseConjunction(), site: op.site };
    }
    return left;
  }

  parseConjunction() {
    let left = this.parseComparison();
    while (this.current.kind === "symbol" && this.current.text === "&&") {
      const op = this.advance();
      left = { kind: "binary", op: op.text, left, right: this.parseComparison(), site: op.site };
    }
    return left;
  }

  parseComparison() {
    let left = this.parseRange();
    if (this.current.kind === "word" && this.current.text === "is") {
      const isTok = this.advance();
      const pattern = this.parsePattern();
      return { kind: "is_expr", target: left, pattern, site: isTok.site };
    }
    if (
      this.current.kind === "symbol" &&
      PURE_COMPARISON_OPERATORS.has(this.current.text)
    ) {
      const op = this.advance();
      const right = this.parseRange();
      return { kind: "binary", op: op.text, left, right, site: op.site };
    }
    return left;
  }

  parseRange() {
    const left = this.parseAdditive();
    if (this.current.kind === "symbol" && this.current.text === "..") {
      const op = this.advance();
      const right = this.parseAdditive();
      return { kind: "range", low: left, high: right, site: op.site };
    }
    return left;
  }

  parseAdditive() {
    let left = this.parseMultiplicative();
    while (
      this.current.kind === "symbol" &&
      (this.current.text === "+" || this.current.text === "-")
    ) {
      const op = this.advance();
      left = {
        kind: "binary",
        op: op.text,
        left,
        right: this.parseMultiplicative(),
        site: op.site,
      };
    }
    return left;
  }

  parseMultiplicative() {
    let left = this.parseWithUpdate();
    while (
      this.current.kind === "symbol" &&
      (this.current.text === "*" || this.current.text === "/" || this.current.text === "%")
    ) {
      const op = this.advance();
      left = { kind: "binary", op: op.text, left, right: this.parseWithUpdate(), site: op.site };
    }
    return left;
  }

  parseWithUpdate() {
    let base = this.parseUnary();
    while (this.current.kind === "word" && this.current.text === "with") {
      const withTok = this.advance();
      this.expect("symbol", "{");
      const updates = [];
      if (!this.match("symbol", "}")) {
        while (true) {
          const fieldTok = this.expect("word", null, "field name");
          this.expect("symbol", "=");
          const value = this.parseExpression();
          updates.push({ field: fieldTok.text, value, site: fieldTok.site });
          if (this.match("symbol", "}")) break;
          this.expect("symbol", ",");
          if (this.match("symbol", "}")) break;
        }
      }
      base = { kind: "with_update", base, updates, site: withTok.site };
    }
    return base;
  }

  parseUnary() {
    if (
      this.current.kind === "symbol" &&
      (this.current.text === "!" || this.current.text === "-")
    ) {
      const op = this.advance();
      return { kind: "unary", op: op.text, operand: this.parseUnary(), site: op.site };
    }
    if (
      this.current.kind === "word" &&
      ["in", "ref", "out", "move"].includes(this.current.text)
    ) {
      const modeTok = this.advance();
      return { kind: "loan_arg", mode: modeTok.text, operand: this.parseUnary(), site: modeTok.site };
    }
    return this.parsePostfix();
  }

  genericFollower() {
    const tok = this.current;
    if (tok.kind === "eof") return MATH_GENERIC_FOLLOW_SYMBOLS.has(tok.follower);
    if (tok.kind === "word") return tok.text === "is" || tok.text === "as";
    if (tok.kind !== "symbol" || !MATH_GENERIC_FOLLOW_SYMBOLS.has(tok.text)) return false;
    if (tok.text === "?") {
      const next = this.peek();
      if (next.site.line === tok.site.line && next.site.column === tok.site.column + 1 &&
          (next.kind === "word" || [".", "?"].includes(next.text))) return false;
    }
    return true;
  }

  tryGenericArguments() {
    if (this.current.kind !== "symbol" || this.current.text !== "<") return null;
    const start = this.index;
    const { line, column } = this.current.site;
    if (this.genericProbeDepth >= MAX_MATH_GENERIC_PROBE_DEPTH) {
      throw new HoldFastError("limit", line, column, "generic-application probe nesting exceeds 256");
    }
    this.genericProbeDepth += 1;
    let accepted = false;
    try {
      this.advance();
      const args = [];
      do {
        const tok = this.current;
        if (this.match("symbol", "'")) {
          const region = this.parseDottedName("region");
          args.push({ kind: "region_arg", name: region.text, site: region.site });
        } else if (this.match("nat")) {
          args.push({ kind: "nat_index", value: parseMathBigInt(tok.text), site: tok.site });
        } else {
          args.push(this.parseType());
        }
        if (this.match("symbol", ">")) break;
        this.expect("symbol", ",");
      } while (!this.match("symbol", ">"));
      accepted = this.genericFollower();
      return accepted ? args : null;
    } catch (err) {
      if (!(err instanceof HoldFastError) || err.kind !== "syntax") throw err;
      return null;
    } finally {
      this.genericProbeDepth -= 1;
      if (!accepted) this.index = start;
    }
  }

  parsePostfix() {
    let target = this.parsePrimaryExpression();
    while (true) {
      if (this.match("symbol", ".")) {
        const memberTok = this.expect("word", null, "member name");
        target = {
          kind: "member",
          object: target,
          member: memberTok.text,
          memberSite: memberTok.site,
          site: memberTok.site,
        };
        continue;
      }
      if (this.match("symbol", "[")) {
        const index = this.parseExpression();
        this.expect("symbol", "]");
        target = { kind: "index", target, index, site: target.site };
        continue;
      }
      const typeArgs = this.tryGenericArguments();
      if (typeArgs) {
        target = { kind: "generic_application", target, typeArgs, site: target.site };
        continue;
      }
      if (this.current.text === "(") {
        const specialization = target.kind === "generic_application" ? target : null;
        const callArgs = this.parseCallArguments();
        target = {
          kind: "call",
          callee: specialization?.target ?? target,
          typeArgs: specialization?.typeArgs ?? [],
          args: callArgs,
          site: target.site,
        };
        continue;
      }
      if (this.match("symbol", "?")) {
        target = { kind: "try_expr", operand: target, site: target.site };
        continue;
      }
      break;
    }
    return target;
  }

  parseCallArguments() {
    this.expect("symbol", "(");
    const args = [];
    if (!this.match("symbol", ")")) {
      while (true) {
        let label = null;
        let labelSite = null;
        if (this.current.kind === "word" && this.peek().text === ":") {
          const lTok = this.advance();
          label = lTok.text;
          labelSite = lTok.site;
          this.expect("symbol", ":");
        }
        let mode = null;
        if (
          this.current.kind === "word" &&
          ["in", "ref", "out", "move"].includes(this.current.text)
        ) {
          mode = this.advance().text;
        }
        const value = this.parseExpression();
        args.push({ label, labelSite, mode, value, site: value.site });
        if (this.match("symbol", ")")) break;
        this.expect("symbol", ",");
        if (this.match("symbol", ")")) break;
      }
    }
    return args;
  }

  parsePrimaryExpression() {
    const tok = this.current;
    if (tok.kind === "nat") {
      this.advance();
      return { kind: "nat", value: parseMathBigInt(tok.text), site: tok.site };
    }
    if (tok.kind === "string") {
      this.advance();
      return { kind: "string", value: tok.text, site: tok.site };
    }
    if (tok.kind === "format") {
      this.advance();
      return { kind: "format_string", segments: tok.segments, site: tok.site };
    }
    if (tok.kind === "word" && (tok.text === "true" || tok.text === "false")) {
      this.advance();
      return { kind: "bool", value: tok.text === "true", site: tok.site };
    }
    if (this.match("word", "match")) {
      this.expect("symbol", "(");
      const scrutinee = this.parseExpression();
      this.expect("symbol", ")");
      this.expect("symbol", "{");
      const arms = [];
      while (this.current.kind !== "eof" && !this.match("symbol", "}")) {
        const pattern = this.parseArmPattern(arms);
        this.expect("symbol", "=>");
        const expr = this.parseExpression();
        this.match("symbol", ",");
        arms.push({ pattern, expr });
      }
      return { kind: "match_expr", scrutinee, arms, site: tok.site };
    }
    if (this.match("symbol", "(")) {
      if (this.match("symbol", ")")) {
        return { kind: "unit", site: tok.site };
      }
      return this.parseGroupOrTuple("tuple", tok.site, () => this.parseExpression());
    }
    if (tok.kind === "word") {
      this.advance();
      return { kind: "name", name: tok.text, site: tok.site };
    }
    throw new HoldFastError(
      "syntax",
      tok.site.line,
      tok.site.column,
      `expected expression, found '${tok.text}'`
    );
  }
}

const MATH_BUILTINS = new Set([
  "VNil",
  "VCons",
  "Prepend",
  "At",
  "FZero",
  "FSucc",
  "Zero",
  "Succ",
  "Some",
  "None",
  "Ok",
  "Err",
]);

let cachedMathSyntax = null;

function parseMathSyntax(sourceText, allowFragment = false) {
  const cached = cachedMathSyntax?.deref();
  if (cached?.sourceText === sourceText) return cached;
  const parser = new MathParser(tokenizeMathSource(sourceText));
  const hasModuleHeader = parser.current.kind === "word" && parser.current.text === "module";
  let module = null;
  let error = null;
  try {
    if (allowFragment && !hasModuleHeader) parser.parseDeclarations();
    else module = parser.parseModule();
  } catch (failure) {
    error = failure;
  }
  const syntax = { sourceText, module, declarations: parser.declarations, error };
  if (hasModuleHeader) cachedMathSyntax = syntaxReference(syntax);
  return syntax;
}

export function projectGrammarSemanticTokens(sourceText) {
  if (typeof sourceText !== "string" || !sourceText.trim()) {
    return { tokens: [], data: [] };
  }
  let declarations;
  try {
    ({ declarations } = parseMathSyntax(sourceText, true));
  } catch {
    return { tokens: [], data: [] };
  }

  const tokenTypeIndices = new Map(
    HOLDFAST_GRAMMAR.semanticTokenTypes.map((name, idx) => [name, idx])
  );
  const moduleTypes = new Set(HOLDFAST_GRAMMAR.typeKeywords);
  const moduleCallables = new Set(MATH_BUILTINS);
  const moduleConstants = new Set();
  const moduleProperties = new Set();

  for (const decl of declarations) {
    if (decl.kind === "record") {
      moduleTypes.add(decl.name);
      for (const prop of decl.properties || []) {
        moduleProperties.add(prop.name);
      }
    } else if (decl.kind === "union") {
      moduleTypes.add(decl.name);
      for (const c of decl.cases || []) {
        moduleCallables.add(c.name);
      }
    } else if (["interface", "impl", "alias"].includes(decl.kind)) {
      moduleTypes.add(decl.name);
    } else if (decl.kind === "constant") {
      moduleConstants.add(decl.name);
    } else if (["function", "definition", "lemma"].includes(decl.kind)) {
      if (decl.isProperty) {
        moduleProperties.add(decl.name);
      } else {
        moduleCallables.add(decl.name);
      }
    }
  }

  const recordedBySite = new Map();
  const positionAt = lspPositionLookup(sourceText);

  function recordToken(site, rawName, typeName, { declaration = false, readonly = false } = {}) {
    if (!site || !rawName || !tokenTypeIndices.has(typeName)) return;
    const baseName = String(rawName).split(".")[0];
    if (!baseName || baseName === "_") return;
    if (HOLDFAST_GRAMMAR_KEYWORD_SET.has(baseName)) return;
    const start = positionAt(site.line, site.column);
    const end = positionAt(site.line, site.column + Array.from(baseName).length);
    const length = end.character - start.character;
    if (length <= 0) return;
    const key = `${start.line}:${start.character}`;
    if (recordedBySite.has(key)) return;
    const modifiers = (declaration ? 1 : 0) | (readonly ? 2 : 0);
    recordedBySite.set(key, {
      line: start.line,
      character: start.character,
      length,
      type: typeName,
      typeIndex: tokenTypeIndices.get(typeName),
      modifiers,
    });
  }

  function walkType(typeNode, typeParams, valueParams, locals) {
    if (!typeNode) return;
    if (typeNode.kind === "mode_type") {
      walkType(typeNode.inner, typeParams, valueParams, locals);
      return;
    }
    if (typeNode.kind === "fn_type") {
      recordToken(typeNode.site, typeNode.fnKind, "type");
      const fnValueParams = new Set(valueParams);
      for (const p of typeNode.params || []) {
        walkType(p.type, typeParams, fnValueParams, locals);
        if (p.name && p.site) {
          fnValueParams.add(p.name);
          recordToken(p.site, p.name, "parameter", { declaration: true, readonly: true });
        }
      }
      walkType(typeNode.result, typeParams, fnValueParams, locals);
      return;
    }
    if (typeNode.kind === "tuple_type") {
      for (const item of typeNode.items || []) {
        walkType(item, typeParams, valueParams, locals);
      }
      return;
    }
    if (typeNode.kind === "region_arg") {
      recordToken(typeNode.site, typeNode.name, "typeParameter", { readonly: true });
      return;
    }
    if (typeNode.kind === "expr_index") {
      walkExpr(typeNode.expr, typeParams, valueParams, locals);
      return;
    }
    if (typeNode.kind === "named_type") {
      const name = typeNode.name;
      if (typeParams.has(name)) {
        recordToken(typeNode.site, name, "typeParameter", { readonly: true });
      } else if (locals.has(name)) {
        recordToken(typeNode.site, name, "variable", { readonly: locals.get(name) });
      } else if (valueParams.has(name)) {
        recordToken(typeNode.site, name, "parameter", { readonly: true });
      } else if (moduleConstants.has(name)) {
        recordToken(typeNode.site, name, "variable", { readonly: true });
      } else {
        recordToken(typeNode.site, name, "type");
      }
      for (const arg of typeNode.args || []) {
        walkType(arg, typeParams, valueParams, locals);
      }
    }
  }

  function walkPattern(pattern, typeParams, valueParams, locals) {
    if (!pattern) return;
    if (pattern.kind === "tuple_pat") {
      for (const item of pattern.items || []) {
        walkPattern(item, typeParams, valueParams, locals);
      }
      return;
    }
    if (pattern.kind === "ctor_pat") {
      recordToken(pattern.site, pattern.name, moduleTypes.has(pattern.name) ? "type" : "function");
      for (const arg of pattern.args || []) {
        if (arg.label && arg.labelSite) {
          recordToken(arg.labelSite, arg.label, "parameter", { readonly: true });
        }
        walkPattern(arg.pattern, typeParams, valueParams, locals);
      }
      return;
    }
    if (pattern.kind === "var_pat") {
      locals.set(pattern.name, true);
      recordToken(pattern.site, pattern.name, "variable", { declaration: true, readonly: true });
    }
  }

  function walkCondition(expr, typeParams, valueParams, locals) {
    if (expr.kind === "binary" && expr.op === "&&") {
      walkCondition(expr.left, typeParams, valueParams, locals);
      walkCondition(expr.right, typeParams, valueParams, locals);
    } else if (expr.kind === "is_expr") {
      walkExpr(expr.target, typeParams, valueParams, locals);
      walkPattern(expr.pattern, typeParams, valueParams, locals);
    } else {
      walkExpr(expr, typeParams, valueParams, locals);
    }
  }

  function walkExpr(expr, typeParams, valueParams, locals) {
    if (!expr) return;
    if (expr.kind === "name") {
      if (locals.has(expr.name)) {
        recordToken(expr.site, expr.name, "variable", { readonly: locals.get(expr.name) });
      } else if (valueParams.has(expr.name)) {
        recordToken(expr.site, expr.name, "parameter", { readonly: true });
      } else if (typeParams.has(expr.name)) {
        recordToken(expr.site, expr.name, "typeParameter", { readonly: true });
      } else if (moduleConstants.has(expr.name) || moduleProperties.has(expr.name)) {
        recordToken(expr.site, expr.name, "variable", { readonly: true });
      } else if (moduleCallables.has(expr.name)) {
        recordToken(expr.site, expr.name, "function");
      } else if (moduleTypes.has(expr.name)) {
        recordToken(expr.site, expr.name, "type");
      }
      return;
    }
    if (expr.kind === "call") {
      if (expr.callee.kind === "name") {
        const cName = expr.callee.name;
        if (valueParams.has(cName)) {
          recordToken(expr.callee.site, cName, "parameter", { readonly: true });
        } else if (locals.has(cName)) {
          recordToken(expr.callee.site, cName, "variable", { readonly: locals.get(cName) });
        } else if (moduleTypes.has(cName)) {
          recordToken(expr.callee.site, cName, "type");
        } else {
          recordToken(expr.callee.site, cName, "function");
        }
      } else if (expr.callee.kind === "member") {
        if (expr.callee.object.kind === "name" && /^[A-Z]/.test(expr.callee.object.name)) {
          recordToken(expr.callee.object.site, expr.callee.object.name, "type");
        } else {
          walkExpr(expr.callee.object, typeParams, valueParams, locals);
        }
        if (expr.callee.memberSite) {
          recordToken(expr.callee.memberSite, expr.callee.member, "function");
        }
      } else {
        walkExpr(expr.callee, typeParams, valueParams, locals);
      }
      for (const tArg of expr.typeArgs || []) {
        walkType(tArg, typeParams, valueParams, locals);
      }
      for (const arg of expr.args || []) {
        if (arg.label && arg.labelSite) {
          recordToken(arg.labelSite, arg.label, "parameter", { readonly: true });
        }
        walkExpr(arg.value, typeParams, valueParams, locals);
      }
      return;
    }
    if (expr.kind === "member") {
      walkExpr(expr.object, typeParams, valueParams, locals);
      if (expr.memberSite) {
        recordToken(expr.memberSite, expr.member, "parameter", { readonly: true });
      }
      return;
    }
    if (expr.kind === "index") {
      walkExpr(expr.target, typeParams, valueParams, locals);
      walkExpr(expr.index, typeParams, valueParams, locals);
      return;
    }
    if (expr.kind === "generic_application") {
      walkExpr(expr.target, typeParams, valueParams, locals);
      for (const tArg of expr.typeArgs) walkType(tArg, typeParams, valueParams, locals);
      return;
    }
    if (expr.kind === "unary" || expr.kind === "loan_arg" || expr.kind === "try_expr") {
      walkExpr(expr.operand, typeParams, valueParams, locals);
      return;
    }
    if (expr.kind === "binary") {
      if (expr.op === "&&" || expr.op === "==>") {
        const rightLocals = new Map(locals);
        walkCondition(expr.left, typeParams, valueParams, rightLocals);
        walkExpr(expr.right, typeParams, valueParams, rightLocals);
        return;
      }
      walkExpr(expr.left, typeParams, valueParams, locals);
      walkExpr(expr.right, typeParams, valueParams, locals);
      return;
    }
    if (expr.kind === "range") {
      walkExpr(expr.low, typeParams, valueParams, locals);
      walkExpr(expr.high, typeParams, valueParams, locals);
      return;
    }
    if (expr.kind === "if_expr") {
      const thenLocals = new Map(locals);
      walkCondition(expr.condition, typeParams, valueParams, thenLocals);
      walkExpr(expr.thenExpr, typeParams, valueParams, thenLocals);
      walkExpr(expr.elseExpr, typeParams, valueParams, locals);
      return;
    }
    if (expr.kind === "is_expr") {
      walkExpr(expr.target, typeParams, valueParams, locals);
      walkPattern(expr.pattern, typeParams, valueParams, new Map(locals));
      return;
    }
    if (expr.kind === "with_update") {
      walkExpr(expr.base, typeParams, valueParams, locals);
      for (const update of expr.updates || []) {
        recordToken(update.site, update.field, "parameter", { readonly: true });
        walkExpr(update.value, typeParams, valueParams, locals);
      }
      return;
    }
    if (expr.kind === "quantifier" || expr.kind === "lambda") {
      const innerParams = new Set(valueParams);
      const innerLocals = new Map(locals);
      for (const p of expr.params || []) {
        if (p.type) walkType(p.type, typeParams, innerParams, innerLocals);
        innerParams.add(p.name);
        innerLocals.delete(p.name);
        recordToken(p.site, p.name, "parameter", { declaration: true, readonly: true });
      }
      if (expr.guard) walkCondition(expr.guard, typeParams, innerParams, innerLocals);
      walkExpr(expr.body, typeParams, innerParams, innerLocals);
      return;
    }
    if (expr.kind === "match_expr") {
      walkExpr(expr.scrutinee, typeParams, valueParams, locals);
      for (const arm of expr.arms || []) {
        const armLocals = new Map(locals);
        walkPattern(arm.pattern, typeParams, valueParams, armLocals);
        walkExpr(arm.expr, typeParams, valueParams, armLocals);
      }
      return;
    }
    if (expr.kind === "tuple") {
      for (const item of expr.items || []) {
        walkExpr(item, typeParams, valueParams, locals);
      }
    }
  }

  function walkBlock(block, typeParams, valueParams, locals) {
    if (!block) return;
    if (block.kind === "expr_body") {
      walkExpr(block.expr, typeParams, valueParams, locals);
      return;
    }
    const blockLocals = new Map(locals);
    for (const stmt of block.statements || []) {
      if (stmt.kind === "return") {
        walkExpr(stmt.value, typeParams, valueParams, blockLocals);
      } else if (stmt.kind === "local") {
        if (stmt.annotation) {
          walkType(stmt.annotation, typeParams, valueParams, blockLocals);
        }
        walkExpr(stmt.value, typeParams, valueParams, blockLocals);
        if (stmt.name !== "_" && stmt.nameSite) {
          const isReadonly = stmt.role !== "var";
          blockLocals.set(stmt.name, isReadonly);
          recordToken(stmt.nameSite, stmt.name, "variable", {
            declaration: true,
            readonly: isReadonly,
          });
        }
      } else if (stmt.kind === "let_pattern") {
        walkExpr(stmt.value, typeParams, valueParams, blockLocals);
        if (stmt.elseBlock) {
          walkBlock(stmt.elseBlock, typeParams, valueParams, new Map(blockLocals));
        }
        walkPattern(stmt.pattern, typeParams, valueParams, blockLocals);
      } else if (stmt.kind === "if_stmt") {
        const thenLocals = new Map(blockLocals);
        walkCondition(stmt.condition, typeParams, valueParams, thenLocals);
        walkBlock(stmt.thenBranch, typeParams, valueParams, thenLocals);
        if (stmt.elseBranch) {
          walkBlock(stmt.elseBranch, typeParams, valueParams, new Map(blockLocals));
        }
      } else if (stmt.kind === "match_stmt") {
        walkExpr(stmt.scrutinee, typeParams, valueParams, blockLocals);
        for (const arm of stmt.arms || []) {
          const armLocals = new Map(blockLocals);
          walkPattern(arm.pattern, typeParams, valueParams, armLocals);
          walkBlock(arm.body, typeParams, valueParams, armLocals);
        }
      } else if (stmt.kind === "foreach_stmt") {
        walkExpr(stmt.range, typeParams, valueParams, blockLocals);
        const loopLocals = new Map(blockLocals);
        for (const binding of [stmt.binder, stmt.index]) {
          if (!binding) continue;
          loopLocals.set(binding.text, true);
          recordToken(binding.site, binding.text, "variable", { declaration: true, readonly: true });
        }
        for (const inv of stmt.invariants || []) {
          walkExpr(inv, typeParams, valueParams, loopLocals);
        }
        walkBlock(stmt.body, typeParams, valueParams, loopLocals);
      } else if (stmt.kind === "while_stmt") {
        walkExpr(stmt.condition, typeParams, valueParams, blockLocals);
        for (const inv of stmt.invariants || []) {
          walkExpr(inv, typeParams, valueParams, blockLocals);
        }
        for (const dec of stmt.decreases || []) {
          walkExpr(dec, typeParams, valueParams, blockLocals);
        }
        walkBlock(stmt.body, typeParams, valueParams, new Map(blockLocals));
      } else if (stmt.kind === "open_stmt") {
        walkBlock(stmt.body, typeParams, valueParams, new Map(blockLocals));
      } else if (stmt.kind === "assign") {
        walkExpr(stmt.target, typeParams, valueParams, blockLocals);
        walkExpr(stmt.value, typeParams, valueParams, blockLocals);
      } else if (stmt.kind === "expr_stmt") {
        walkExpr(stmt.expr, typeParams, valueParams, blockLocals);
      }
    }
  }

  function walkProof(proof, typeParams, valueParams, locals) {
    if (!proof) return;
    for (const step of proof.steps || []) {
      if (step.kind === "assert") {
        walkExpr(step.prop, typeParams, valueParams, locals);
      }
    }
  }

  for (const decl of declarations) {
    const typeParams = new Set();
    const valueParams = new Set();
    for (const gp of decl.generics || []) {
      if (gp.mode === "type" || gp.mode === "region") {
        typeParams.add(gp.name);
        recordToken(gp.site, gp.name, "typeParameter", { declaration: true, readonly: true });
      } else {
        walkType(gp.valueType, typeParams, valueParams, new Map());
        valueParams.add(gp.name);
        recordToken(gp.site, gp.name, "parameter", { declaration: true, readonly: true });
      }
    }
    if (decl.kind === "alias") {
      recordToken(decl.site, decl.name, "type", { declaration: true, readonly: true });
      walkType(decl.targetType, typeParams, valueParams, new Map());
    } else if (decl.kind === "record") {
      recordToken(decl.site, decl.name, "type", { declaration: true, readonly: true });
      for (const f of decl.fields || []) {
        walkType(f.type, typeParams, valueParams, new Map());
        valueParams.add(f.name);
        recordToken(f.site, f.name, "parameter", { declaration: true, readonly: true });
      }
      for (const inv of decl.invariants || []) {
        recordToken(inv.site, inv.name, "function", { declaration: true, readonly: true });
        walkExpr(inv.expr, typeParams, valueParams, new Map());
      }
      for (const prop of decl.properties || []) {
        walkType(prop.type, typeParams, valueParams, new Map());
        recordToken(prop.site, prop.name, "function", { declaration: true, readonly: true });
        walkExpr(prop.expr, typeParams, valueParams, new Map());
      }
    } else if (decl.kind === "union") {
      recordToken(decl.site, decl.name, "type", { declaration: true, readonly: true });
      for (const c of decl.cases || []) {
        recordToken(c.site, c.name, "function", { declaration: true, readonly: true });
        const caseParams = new Set(valueParams);
        for (const f of c.fields || []) {
          walkType(f.type, typeParams, caseParams, new Map());
          caseParams.add(f.name);
          recordToken(f.site, f.name, "parameter", { declaration: true, readonly: true });
        }
      }
    } else if (["interface", "impl"].includes(decl.kind)) {
      recordToken(decl.site, decl.name, "type", { declaration: true, readonly: true });
    } else if (decl.kind === "constant") {
      walkType(decl.valueType, typeParams, valueParams, new Map());
      recordToken(decl.site, decl.name, "variable", { declaration: true, readonly: true });
      walkExpr(decl.value, typeParams, valueParams, new Map());
    } else if (["lemma", "function", "definition"].includes(decl.kind)) {
      for (const p of decl.parameters || []) {
        if (p.name && p.name !== "this") {
          valueParams.add(p.name);
        }
      }
      if (decl.returnType) {
        walkType(decl.returnType, typeParams, valueParams, new Map());
      }
      recordToken(decl.site, decl.name, decl.isProperty ? "variable" : "function", {
        declaration: true,
        readonly: Boolean(decl.isProperty),
      });
      for (const p of decl.parameters || []) {
        walkType(p.type, typeParams, valueParams, new Map());
        if (p.name && p.name !== "this") {
          recordToken(p.site, p.name, "parameter", {
            declaration: true,
            readonly: p.mode !== "ref" && p.mode !== "out",
          });
        }
      }
      const proofParams = new Set(valueParams);
      if (decl.contracts) {
        for (const precondition of decl.contracts.requires || []) {
          walkExpr(precondition.expr, typeParams, valueParams, new Map());
        }
        for (const postcondition of decl.contracts.ensures || []) {
          walkExpr(postcondition.expr, typeParams, valueParams, new Map());
          if (postcondition.expr && postcondition.expr.kind === "quantifier") {
            for (const quantifiedParameter of postcondition.expr.params || []) {
              proofParams.add(quantifiedParameter.name);
            }
          }
        }
        if (decl.contracts.decreases) {
          walkExpr(decl.contracts.decreases, typeParams, valueParams, new Map());
        }
      }
      if (decl.proof) {
        walkProof(decl.proof, typeParams, proofParams, new Map());
      }
      if (decl.body) {
        walkBlock(decl.body, typeParams, valueParams, new Map());
      }
    }
  }

  const sorted = [...recordedBySite.values()].sort(
    (a, b) => a.line - b.line || a.character - b.character
  );
  const tokens = [];
  const data = [];
  let previousLine = 0;
  let previousCharacter = 0;
  for (const token of sorted) {
    if (
      tokens.length > 0 &&
      token.line === tokens[tokens.length - 1].line &&
      token.character < tokens[tokens.length - 1].character + tokens[tokens.length - 1].length
    ) {
      continue;
    }
    tokens.push(token);
    data.push(
      token.line - previousLine,
      token.line === previousLine ? token.character - previousCharacter : token.character,
      token.length,
      token.typeIndex,
      token.modifiers
    );
    previousLine = token.line;
    previousCharacter = token.character;
  }
  return { tokens, data };
}

const HOLDFAST_GENERIC_ANGLE_SOURCE =
  "<(?=[A-Za-z_0-9'?(](?:[-~]>|[-~](?!>)|[^<>=\\r\\n;{}&|~-]|<[^<>=\\r\\n;{}&|]*>)*>)";
const HOLDFAST_CALL_SUFFIX_SOURCE = `\\s*(?:${HOLDFAST_GENERIC_ANGLE_SOURCE}(?:[-~]>|[-~](?!>)|[^<>=\\r\\n;{}&|~-]|<[^<>=\\r\\n;{}&|]*>)*>\\s*\\(|\\()`;
const HOLDFAST_NUM_SUFFIX_SOURCE = "(?:u8|u16|u32|u64|usize|byte|i8|i16|i32|i64)?\\b";
const HOLDFAST_OPERATOR_SOURCE =
  "<==>|==>|\\.\\.|=>|->|~>|\\|>|==|!=|<=|>=|&&|\\|\\||[+*/%&|^-]=|[+*\\/%!=<>~^&|?$-]";

export const HOLDFAST_LEXICAL_PATTERNS = Object.freeze({
  calculation: /\bcalc(?=\s*(?:\{|$))/,
  regionParam: /'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*/,
  unificationVar: /\?[A-Za-z_][A-Za-z0-9_]*/,
  regionOrVarPrefix:
    /^(?:'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*|\?[A-Za-z_][A-Za-z0-9_]*)/,
  hexNumber: new RegExp(`0[xX][0-9A-Fa-f](?:_?[0-9A-Fa-f])*${HOLDFAST_NUM_SUFFIX_SOURCE}`),
  binNumber: new RegExp(`0[bB][01](?:_?[01])*${HOLDFAST_NUM_SUFFIX_SOURCE}`),
  decNumber: new RegExp(`[0-9](?:_?[0-9])*${HOLDFAST_NUM_SUFFIX_SOURCE}`),
  bareNumber: /0[xX][0-9A-Fa-f](?:_?[0-9A-Fa-f])*|0[bB][01](?:_?[01])*|[0-9](?:_?[0-9])*/,
  anyNumberPrefix: new RegExp(
    `^(?:0[xX][0-9A-Fa-f](?:_?[0-9A-Fa-f])*|0[bB][01](?:_?[01])*|[0-9](?:_?[0-9])*)${HOLDFAST_NUM_SUFFIX_SOURCE}`
  ),
  genericOpen: new RegExp(HOLDFAST_GENERIC_ANGLE_SOURCE),
  genericOpenPrefix: new RegExp(`^${HOLDFAST_GENERIC_ANGLE_SOURCE}`),
  callableWord: new RegExp(`[A-Za-z_][A-Za-z0-9_]*(?=${HOLDFAST_CALL_SUFFIX_SOURCE})`),
  callableSuffixPrefix: new RegExp(`^${HOLDFAST_CALL_SUFFIX_SOURCE}`),
  genericTypeWord: new RegExp(`[A-Za-z_][A-Za-z0-9_]*(?=\\s*${HOLDFAST_GENERIC_ANGLE_SOURCE})`),
  typeParamWord: /\b(?:T[A-Z][A-Za-z0-9_]*|[A-Z])\b/,
  typeParamExact: /^(?:T[A-Z][A-Za-z0-9_]*|[A-Z])$/,
  operator: new RegExp(HOLDFAST_OPERATOR_SOURCE),
  operatorPrefix: new RegExp(`^(?:${HOLDFAST_OPERATOR_SOURCE})`),
});

export function buildHoldFastMonarchLanguage() {
  return {
    keywords: [...HOLDFAST_GRAMMAR.keywords],
    typeKeywords: [...HOLDFAST_GRAMMAR.typeKeywords],
    callableTypeKeywords: ["Fn", "FnMut", "FnOnce"],
    constants: [...HOLDFAST_GRAMMAR.constants],
    tokenizer: {
      root: [
        [/[ \t\r\n]+/, "white"],
        [/\/\/.*$/, "comment"],
        [/\/\*/, "comment", "@blockComment"],
        [/"""+/, "string", "@rawString"],
        [/\$"/, "string", "@formatString"],
        [/"(?:\\.|[^"\\])*"/, "string"],
        [/'(?:\\.|[^'\\\r\n])'/, "string"],
        [HOLDFAST_LEXICAL_PATTERNS.regionParam, "typeParameter"],
        [HOLDFAST_LEXICAL_PATTERNS.unificationVar, "typeParameter"],
        [HOLDFAST_LEXICAL_PATTERNS.hexNumber, "number"],
        [HOLDFAST_LEXICAL_PATTERNS.binNumber, "number"],
        [HOLDFAST_LEXICAL_PATTERNS.decNumber, "number"],
        [HOLDFAST_LEXICAL_PATTERNS.calculation, "keyword"],
        [HOLDFAST_LEXICAL_PATTERNS.genericOpen, { token: "delimiter.angle", next: "@genericArgs" }],
        [
          /\b(?:record|union|inductive|coinductive|interface|type|alias)\b(?=\s+[A-Za-z_][A-Za-z0-9_]*)/,
          { token: "keyword", next: "@typeDeclarationName" },
        ],
        [
          /[a-z_][A-Za-z0-9_]*(?=\s*:(?!:))/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "parameter",
            },
          },
        ],
        [
          /[a-z_][A-Za-z0-9_]*(?=\s*=>)/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "parameter",
            },
          },
        ],
        [
          HOLDFAST_LEXICAL_PATTERNS.callableWord,
          {
            cases: {
              "@keywords": "keyword",
              "@callableTypeKeywords": "type",
              "@constants": "constant",
              "@default": "function",
            },
          },
        ],
        [
          HOLDFAST_LEXICAL_PATTERNS.genericTypeWord,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "type",
            },
          },
        ],
        [
          HOLDFAST_LEXICAL_PATTERNS.typeParamWord,
          {
            cases: {
              "@typeKeywords": "type",
              "@default": "typeParameter",
            },
          },
        ],
        [
          /[A-Z][A-Za-z0-9_]*(?=\s+[A-Za-z_][A-Za-z0-9_]*)/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "type",
            },
          },
        ],
        [
          /[A-Za-z_][A-Za-z0-9_]*/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "identifier",
            },
          },
        ],
        [HOLDFAST_LEXICAL_PATTERNS.operator, "operator"],
        [/[{}()\[\]]/, "@brackets"],
        [/[;,.:@@]/, "delimiter"],
      ],
      typeDeclarationName: [
        [/[ \t]+/, "white"],
        [
          /[A-Za-z_][A-Za-z0-9_]*/,
          {
            cases: {
              "@keywords": { token: "keyword", next: "@pop" },
              "@typeKeywords": { token: "type", next: "@pop" },
              "@default": { token: "type", next: "@pop" },
            },
          },
        ],
        [/./, { token: "@rematch", next: "@pop" }],
      ],
      genericArgs: [
        [/[ \t\r\n]+/, "white"],
        [/\/\/.*$/, "comment"],
        [/\/\*/, "comment", "@blockComment"],
        [HOLDFAST_LEXICAL_PATTERNS.genericOpen, { token: "delimiter.angle", next: "@genericArgs" }],
        [/[-~]>/, "operator"],
        [/>/, { token: "delimiter.angle", next: "@pop" }],
        [/[;{}]/, { token: "@rematch", next: "@popall" }],
        [HOLDFAST_LEXICAL_PATTERNS.regionParam, "typeParameter"],
        [HOLDFAST_LEXICAL_PATTERNS.unificationVar, "typeParameter"],
        [HOLDFAST_LEXICAL_PATTERNS.bareNumber, "number"],
        [
          /[A-Za-z_][A-Za-z0-9_]*(?=\s*<)/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@default": "type",
            },
          },
        ],
        [
          HOLDFAST_LEXICAL_PATTERNS.typeParamWord,
          {
            cases: {
              "@typeKeywords": "type",
              "@default": "typeParameter",
            },
          },
        ],
        [
          /[A-Z][A-Za-z0-9_]*/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "typeParameter",
            },
          },
        ],
        [
          /[a-z_][A-Za-z0-9_]*(?=\s*\()/,
          {
            cases: {
              "@keywords": "keyword",
              "@default": "function",
            },
          },
        ],
        [
          /[a-z_][A-Za-z0-9_]*/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "parameter",
            },
          },
        ],
        [/[,:.]/, "delimiter"],
        [/[()\[\]]/, "@brackets"],
        [/[+*\/%-]/, "operator"],
      ],
      blockComment: [
        [/[^/*]+/, "comment"],
        [/\/\*/, "comment", "@push"],
        [/\*\//, "comment", "@pop"],
        [/[/*]/, "comment"],
      ],
      rawString: [
        [/"""+/, "string", "@pop"],
        [/[^"]+/, "string"],
        [/"/, "string"],
      ],
      formatString: [
        [/\{\{/, "string"],
        [/\}\}/, "string"],
        [/\{/, { token: "delimiter", next: "@formatHole" }],
        [/\\./, "string"],
        [/"/, { token: "string", next: "@pop" }],
        [/[^"\\{}]+/, "string"],
      ],
      formatHole: [
        [/[ \t\r\n]+/, "white"],
        [/\}/, { token: "delimiter", next: "@pop" }],
        [/:/, "delimiter"],
        [
          /[A-Za-z_][A-Za-z0-9_]*(?=\s*\()/,
          {
            cases: {
              "@keywords": "keyword",
              "@callableTypeKeywords": "type",
              "@default": "function",
            },
          },
        ],
        [
          /[A-Za-z_][A-Za-z0-9_]*/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "identifier",
            },
          },
        ],
        [/[0-9](?:_?[0-9])*/, "number"],
        [/[()\[\].,+*\/%-]/, "delimiter"],
      ],
    },
  };
}

function escapeHoldFastHtml(text) {
  return String(text)
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;");
}

export function highlightHoldFastCodeHtml(sourceText) {
  if (typeof sourceText !== "string" || !sourceText) return "";
  const semantic = projectGrammarSemanticTokens(sourceText);
  const tokensByPosition = new Map();
  for (const token of semantic.tokens) {
    tokensByPosition.set(`${token.line}:${token.character}`, token);
  }
  const lines = sourceText.split("\n");
  const renderedLines = [];
  for (let lineIndex = 0; lineIndex < lines.length; lineIndex += 1) {
    const line = lines[lineIndex];
    let column = 0;
    let out = "";
    let genericDepth = 0;
    while (column < line.length) {
      const rest = line.slice(column);
      const whitespace = /^[ \t\r]+/.exec(rest);
      if (whitespace) {
        out += whitespace[0];
        column += whitespace[0].length;
        continue;
      }
      if (rest.startsWith("//")) {
        out += `<span class="tok-comment">${escapeHoldFastHtml(rest)}</span>`;
        break;
      }
      const stringMatch = /^(?:\$"(?:\\.|[^"\\])*"|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])')/.exec(rest);
      if (stringMatch) {
        out += `<span class="tok-string">${escapeHoldFastHtml(stringMatch[0])}</span>`;
        column += stringMatch[0].length;
        continue;
      }
      const regionOrVar = HOLDFAST_LEXICAL_PATTERNS.regionOrVarPrefix.exec(rest);
      if (regionOrVar) {
        out += `<span class="tok-typeParameter">${escapeHoldFastHtml(regionOrVar[0])}</span>`;
        column += regionOrVar[0].length;
        continue;
      }
      const numberMatch = HOLDFAST_LEXICAL_PATTERNS.anyNumberPrefix.exec(rest);
      if (numberMatch) {
        out += `<span class="tok-number">${escapeHoldFastHtml(numberMatch[0])}</span>`;
        column += numberMatch[0].length;
        continue;
      }
      const wordMatch = /^[A-Za-z_][A-Za-z0-9_]*/.exec(rest);
      if (wordMatch) {
        const word = wordMatch[0];
        const semanticToken = tokensByPosition.get(`${lineIndex}:${column}`);
        const afterWord = rest.slice(word.length);
        let tokenClass = null;
        if (HOLDFAST_GRAMMAR_KEYWORD_SET.has(word) ||
            (word === "calc" && HOLDFAST_LEXICAL_PATTERNS.calculation.exec(rest)?.index === 0)) {
          tokenClass = "keyword";
        } else if (semanticToken) {
          tokenClass = semanticToken.type;
        } else if (HOLDFAST_GRAMMAR_TYPE_KEYWORD_SET.has(word)) {
          tokenClass = "type";
        } else if (HOLDFAST_GRAMMAR_CONSTANT_SET.has(word)) {
          tokenClass = "constant";
        } else if (HOLDFAST_LEXICAL_PATTERNS.typeParamExact.test(word)) {
          tokenClass = "typeParameter";
        } else if (HOLDFAST_LEXICAL_PATTERNS.callableSuffixPrefix.test(afterWord)) {
          tokenClass = "function";
        } else if (genericDepth > 0) {
          tokenClass = /^[A-Z]/.test(word) ? "typeParameter" : "parameter";
        } else if (/^[A-Z]/.test(word)) {
          tokenClass = "type";
        }
        out += tokenClass
          ? `<span class="tok-${tokenClass}">${escapeHoldFastHtml(word)}</span>`
          : escapeHoldFastHtml(word);
        column += word.length;
        continue;
      }
      if (HOLDFAST_LEXICAL_PATTERNS.genericOpenPrefix.test(rest)) {
        genericDepth += 1;
        out += `<span class="tok-angle">&lt;</span>`;
        column += 1;
        continue;
      }
      if (genericDepth > 0 && rest[0] === ">" && !rest.startsWith(">=")) {
        genericDepth -= 1;
        out += `<span class="tok-angle">&gt;</span>`;
        column += 1;
        continue;
      }
      const operatorMatch = HOLDFAST_LEXICAL_PATTERNS.operatorPrefix.exec(rest);
      if (operatorMatch) {
        out += `<span class="tok-operator">${escapeHoldFastHtml(operatorMatch[0])}</span>`;
        column += operatorMatch[0].length;
        continue;
      }
      out += escapeHoldFastHtml(rest[0]);
      column += 1;
    }
    renderedLines.push(out);
  }
  return renderedLines.join("\n");
}

function valuesEqual(a, b, step) {
  step();
  if (a === b) return true;
  if (typeof a !== typeof b || a === null || b === null) return false;
  if (typeof a === "object") {
    if (a.__kind !== b.__kind) return false;
    if (a.__kind === "unit") return true;
    if (a.__kind === "tuple" || a.__kind === "vec") {
      if (a.__kind === "vec" && a.length !== b.length) return false;
      return a.items.length === b.items.length && a.items.every((item, idx) => valuesEqual(item, b.items[idx], step));
    }
    if (a.__kind === "fin") {
      return a.index === b.index && a.bound === b.bound;
    }
    if (a.__kind === "record") {
      if (a.typeName !== b.typeName) return false;
      const keysA = Object.keys(a.fields);
      const keysB = Object.keys(b.fields);
      if (keysA.length !== keysB.length) return false;
      return keysA.every((k) => valuesEqual(a.fields[k], b.fields[k], step));
    }
    if (a.__kind === "ctor") {
      if (a.name !== b.name || a.args.length !== b.args.length) return false;
      return a.args.every((arg, idx) => valuesEqual(arg, b.args[idx], step));
    }
  }
  return false;
}

function mathEscape(source, offset, line, column) {
  const code = source[offset + 1];
  const escapes = { n: "\n", r: "\r", t: "\t", '"': '"', "'": "'", "\\": "\\", "0": "\0" };
  if (Object.hasOwn(escapes, code)) return { value: escapes[code], end: offset + 2 };
  const scalar = /^\\u\{([0-9a-fA-F]{1,6})\}/.exec(source.slice(offset, offset + 10));
  if (scalar) {
    const cp = parseInt(scalar[1], 16);
    if (cp <= 0x10ffff && !(cp >= 0xd800 && cp <= 0xdfff)) {
      return { value: String.fromCodePoint(cp), end: offset + scalar[0].length };
    }
  }
  throw new HoldFastError("syntax", line, column, "invalid string escape");
}

function readFormatTemplate(source, start, line, column, depth) {
  if (depth > MAX_EXPRESSION_DEPTH) throw new HoldFastError("limit", line, column, "format nesting exceeds limit");
  const segments = [];
  let literal = "";
  let index = start + 2;
  column += 2;
  while (index < source.length && !/[\r\n]/.test(source[index])) {
    const ch = source[index];
    if (ch === '"') {
      if (literal) segments.push({ kind: "text", value: literal });
      return { segments, end: index + 1, column: column + 1 };
    }
    if (ch === "\\") {
      const escape = mathEscape(source, index, line, column);
      literal += escape.value;
      column += escape.end - index;
      index = escape.end;
    } else if (source.startsWith("{{", index) || source.startsWith("}}", index)) {
      literal += ch;
      index += 2;
      column += 2;
    } else if (ch === "{") {
      if (literal) segments.push({ kind: "text", value: literal });
      literal = "";
      const tokens = tokenizeMathSource(source, { hole: { index: index + 1, line, column: column + 1, depth } });
      const parser = new MathParser(tokens);
      const expr = parser.parseExpression();
      if (parser.current.kind !== "eof") {
        throw new HoldFastError("syntax", line, parser.current.site.column, "unexpected token in interpolation hole");
      }
      index = parser.current.offset;
      column = parser.current.site.column;
      let spec = "";
      if (source[index] === ":") {
        const match = /^:([^\s"'{}()[\]:]+)\}/u.exec(source.slice(index));
        if (!match) throw new HoldFastError("syntax", line, column, "invalid interpolation format specifier");
        spec = match[1];
        index += spec.length + 1;
        column += Array.from(spec).length + 1;
      }
      if (source[index] !== "}") throw new HoldFastError("syntax", line, column, "unclosed interpolation hole");
      segments.push({ kind: "hole", expr, spec });
      index += 1;
      column += 1;
    } else if (ch === "}") {
      throw new HoldFastError("syntax", line, column, "unescaped closing brace in format string");
    } else {
      const codepoint = String.fromCodePoint(source.codePointAt(index));
      literal += codepoint;
      index += codepoint.length;
      column += 1;
    }
  }
  throw new HoldFastError("syntax", line, column, "unterminated format string");
}

function scalarOperator(op) {
  if (op === "==" || op === "!=") return { operand: "same", result: "bool" };
  if (["&&", "||", "!"].includes(op)) return { operand: "bool", result: "bool" };
  return { operand: "Nat", result: PURE_COMPARISON_OPERATORS.has(op) ? "bool" : "Nat" };
}

function mathType(name, ...args) {
  return { kind: "named_type", name, args };
}

const MATH_NAT = mathType("Nat");
const MATH_BOOL = mathType("bool");
const MATH_UNIT = mathType("Unit");
const MATH_SHAPES = new Set(["Nat", "bool", "Unit", "Vec", "Fin", "Option", "Result", "TextBuilder"]);
const MATH_CASES = new Map([
  ["bool", ["true", "false"]], ["Nat", ["Zero", "Succ"]],
  ["Option", ["Some", "None"]], ["Result", ["Ok", "Err"]],
]);
const INTEGER_FORMATS = new Set(["", "d", "x", "X", "x2", "X2", "x4", "X4", "x8", "X8", "b"]);

function mathIndex(value) {
  return value == null ? null : { kind: "nat_index", value };
}

function mathFailure(node, message, kind = "type") {
  throw new HoldFastError(kind, node.site.line, node.site.column, message);
}

function bindMathType(env, node, type, writable = false) {
  const name = node.name ?? node.text;
  if (name === "_") return;
  if (env.has(name)) mathFailure(node, `duplicate or invalid local binding '${name}'`, "name");
  env.set(name, { type, writable });
}

// Keep parser type nodes. A null component is unknown, never an invented value.
// Proof search, type-level computation and full unification belong to the native checker.
class MathChecker {
  constructor() {
    this.records = new Map();
    this.unions = new Map();
    this.unionConstructors = new Map();
    this.callables = new Map();
    this.constantTypes = new Map();
    this.steps = 0;
    this.depth = 0;
    this.compared = new WeakMap();
  }

  step(node, depth = 0) {
    if (++this.steps > 20000) mathFailure(node, "mathematical checking exceeded step limit", "limit");
    if (depth >= MAX_EXPRESSION_DEPTH) mathFailure(node, "mathematical checking exceeded nesting limit", "limit");
  }

  shape(type) {
    if (type?.kind !== "named_type") return type?.kind;
    const name = type.name;
    return MATH_SHAPES.has(name) || this.records.has(name) || this.unions.has(name) ? name : null;
  }

  expect(expected, actual, node, reason, depth = 0) {
    while (expected?.kind === "mode_type") expected = expected.inner;
    while (actual?.kind === "mode_type") actual = actual.inner;
    if (!expected || !actual || expected === actual) return;
    this.step(node, depth);
    const left = this.shape(expected);
    const right = this.shape(actual);
    if (!left || !right) return;
    if (left !== right) mathFailure(node, reason ?? `expected ${left}, got ${right}`);
    if (left === "nat_index" && expected.value !== actual.value) {
      mathFailure(node, `index mismatch: expected ${expected.value}, got ${actual.value}`);
    }
    if (left === "tuple_type") {
      // Reusing one local in both slots builds a type DAG. Visit each tuple pair once.
      let seen = this.compared.get(expected);
      if (seen?.has(actual)) return;
      if (expected.items.length !== actual.items.length) mathFailure(node, "tuple arity mismatch");
      expected.items.forEach((item, i) => this.expect(item, actual.items[i], node, null, depth + 1));
      if (!seen) {
        seen = new WeakSet();
        this.compared.set(expected, seen);
      }
      seen.add(actual);
    } else if (left === "fn_type") {
      if (expected.params.length !== actual.params.length) mathFailure(node, "callable arity mismatch");
      expected.params.forEach((param, i) => this.expect(param.type, actual.params[i].type, node, null, depth + 1));
      this.expect(expected.result, actual.result, node, null, depth + 1);
    } else if (expected.args && actual.args) {
      expected.args.forEach((arg, i) => this.expect(arg, actual.args[i], node, null, depth + 1));
    }
  }

  declaration(decl) {
    this.step(decl);
    const env = new Map();
    for (const generic of decl.generics ?? []) {
      if (generic.valueType) bindMathType(env, generic, generic.valueType);
    }
    if (decl.kind === "constant") {
      this.value(decl.value, env, decl.valueType);
      this.constantTypes.set(decl.name, decl.valueType);
    } else if (decl.kind === "union") {
      this.unions.set(decl.name, decl);
      for (const variant of decl.cases) {
        this.unionConstructors.set(variant.name, { ...variant, result: mathType(decl.name) });
      }
    } else if (decl.kind === "record") {
      this.records.set(decl.name, decl);
      env.set("this", { type: mathType(decl.name) });
      for (const field of decl.fields) bindMathType(env, field, field.type);
      for (const clause of decl.invariants) this.condition(clause.expr, env, "invariant");
      for (const prop of decl.properties) this.value(prop.expr, env, prop.type);
    } else if (decl.contracts) {
      if (decl.kind !== "lemma") this.callables.set(decl.name, decl);
      for (const param of decl.parameters) bindMathType(env, param, param.type, writableLoan(param));
      for (const clause of decl.contracts.requires) this.condition(clause.expr, env, clause.role);
      if (decl.contracts.decreases) this.expression(decl.contracts.decreases, env);
      if (decl.body && !this.block(decl.body, env, decl.returnType)) {
        this.expect(decl.returnType, MATH_UNIT, decl.body, "a value must be returned on every path");
      }
      if (decl.returnType) env.set("result", { type: decl.returnType });
      for (const clause of decl.contracts.ensures) this.condition(clause.expr, env, clause.role);
      for (const step of decl.proof?.steps ?? []) this.condition(step.prop, env, "assertion");
    }
  }

  condition(expr, env, role) {
    const yes = new Map(env);
    this.expect(MATH_BOOL, this.expression(expr, env, yes), expr, `${role} must be bool`);
    return yes;
  }

  value(expr, env, expected) {
    const actual = this.expression(expr, env, null, expected);
    this.expect(expected, actual, expr);
    return actual;
  }

  block(block, outer, result, depth = 0) {
    this.step(block);
    if (depth >= MAX_BLOCK_DEPTH) mathFailure(block, "mathematical block exceeds nesting limit", "limit");
    if (block.kind === "expr_body") {
      this.value(block.expr, outer, result);
      return true;
    }
    const env = new Map(outer);
    let returns = false;
    for (const stmt of block.statements) {
      this.step(stmt);
      if (stmt.kind === "return") {
        this.value(stmt.value, env, result);
        returns = true;
      } else if (stmt.kind === "local") {
        const actual = this.value(stmt.value, env, stmt.annotation);
        bindMathType(env, { name: stmt.name, site: stmt.nameSite }, stmt.annotation ?? actual, stmt.role === "var");
      } else if (stmt.kind === "let_pattern") {
        const type = this.expression(stmt.value, env);
        if (stmt.elseBlock && !this.block(stmt.elseBlock, env, result, depth + 1)) {
          mathFailure(stmt.elseBlock, "pattern binding else branch must return");
        }
        this.pattern(stmt.pattern, type, env, !stmt.elseBlock);
      } else if (stmt.kind === "if_stmt") {
        const yes = this.condition(stmt.condition, env, "if condition");
        const thenReturns = this.block(stmt.thenBranch, yes, result, depth + 1);
        const elseReturns = stmt.elseBranch && this.block(stmt.elseBranch, env, result, depth + 1);
        if (thenReturns && elseReturns) returns = true;
      } else if (stmt.kind === "match_stmt") {
        const arms = this.match(stmt, env, (arm, scope) => this.block(arm.body, scope, result, depth + 1));
        if (arms.every(Boolean)) returns = true;
      } else if (stmt.kind === "open_stmt") {
        if (this.block(stmt.body, env, result, depth + 1)) returns = true;
      } else if (stmt.kind === "foreach_stmt" || stmt.kind === "while_stmt") {
        const scope = new Map(env);
        if (stmt.kind === "foreach_stmt") {
          const range = this.expression(stmt.range, env);
          const numeric = stmt.range.kind === "range";
          if (!numeric) this.expect(mathType("Vec"), range, stmt.range);
          bindMathType(scope, stmt.binder, numeric ? MATH_NAT : range?.args?.[0]);
          if (stmt.index) bindMathType(scope, stmt.index, MATH_NAT);
        } else {
          this.condition(stmt.condition, env, "while condition");
          for (const measure of stmt.decreases) this.expression(measure, env);
        }
        for (const invariant of stmt.invariants) this.condition(invariant, scope, "invariant");
        this.block(stmt.body, scope, result, depth + 1);
      } else if (stmt.kind === "assign") {
        const type = this.writable(stmt.target, env);
        const actual = this.expression(stmt.value, env);
        if (stmt.op !== "=") {
          this.expect(MATH_NAT, type, stmt.target);
          this.expect(MATH_NAT, actual, stmt.value);
        }
        this.expect(type, actual, stmt.value);
      } else if (stmt.kind === "expr_stmt") {
        const value = this.expression(stmt.expr, env);
        const callee = stmt.expr.callee;
        if (value?.name === "TextBuilder" && callee?.member === "Write" && callee.object.kind === "name") {
          this.writable(callee.object, env);
        }
      } else {
        mathFailure(stmt, "statement requires the native compiler", "unsupported");
      }
    }
    return returns;
  }

  writable(target, env) {
    if (target.kind !== "name") mathFailure(target, "field and indexed assignments require the native compiler", "unsupported");
    const binding = env.get(target.name);
    if (!binding) mathFailure(target, `unknown variable '${target.name}'`, "name");
    if (!binding.writable) mathFailure(target, `cannot assign to immutable binding '${target.name}'; declare it with 'var' or 'ref'`);
    return binding.type;
  }

  constructorType(name, type) {
    if (this.records.has(name)) return { fields: this.records.get(name).fields, result: mathType(name) };
    if (this.unionConstructors.has(name)) return this.unionConstructors.get(name);
    if (name === "Zero" || name === "Succ") {
      return { fields: name === "Zero" ? [] : [{ type: MATH_NAT }], result: MATH_NAT };
    }
    if (name === "None" || name === "Some" || name === "Ok" || name === "Err") {
      const result = name === "None" || name === "Some" ? mathType("Option") : mathType("Result");
      const payloadIndex = name === "Err" ? 1 : 0;
      const field = { name: name === "Err" ? "Error" : "Value", type: type?.args?.[payloadIndex] };
      return { fields: name === "None" ? [] : [field], result, payloadIndex };
    }
    return null;
  }

  pattern(pat, type, env, irrefutable = false, depth = 0) {
    this.step(pat, depth);
    if (pat.kind === "wildcard") return;
    if (pat.kind === "var_pat") return bindMathType(env, pat, type);
    if (pat.kind === "unit_pat") return this.expect(MATH_UNIT, type, pat);
    if (pat.kind === "tuple_pat") {
      this.expect({ kind: "tuple_type", items: Array(pat.items.length).fill(null) }, type, pat);
      pat.items.forEach((item, i) => this.pattern(item, type?.items?.[i], env, irrefutable, depth + 1));
      return;
    }
    if (irrefutable && !this.records.has(pat.name)) mathFailure(pat, "local pattern binding requires an irrefutable pattern");
    if (pat.kind === "nat_pat") return this.expect(MATH_NAT, type, pat);
    if (pat.kind === "bool_pat") return this.expect(MATH_BOOL, type, pat);
    const ctor = this.constructorType(pat.name, type);
    if (!ctor) mathFailure(pat, `unknown constructor '${pat.name}'`, "name");
    this.expect(ctor.result, type, pat);
    if (pat.args.length !== ctor.fields.length) mathFailure(pat, `pattern '${pat.name}' expects ${ctor.fields.length} field(s)`);
    pat.args.forEach((arg, i) => {
      const field = ctor.fields[i];
      if (arg.label !== null && arg.label !== field.name) mathFailure(pat, "field pattern labels must match declaration order");
      this.pattern(arg.pattern, field.type, env, irrefutable, depth + 1);
    });
  }

  match(expr, env, visit) {
    const type = this.expression(expr.scrutinee, env);
    const cases = this.unions.get(type?.name)?.cases.map(c => c.name) ?? MATH_CASES.get(type?.name);
    const missing = new Set(cases);
    const results = expr.arms.map(arm => {
      const scope = new Map(env);
      const pat = arm.pattern;
      this.pattern(pat, type, scope);
      if (pat.kind === "wildcard" || pat.kind === "var_pat") missing.clear();
      if (pat.kind === "ctor_pat") missing.delete(pat.name);
      if (pat.kind === "nat_pat" && pat.value === 0n) missing.delete("Zero");
      if (pat.kind === "bool_pat") missing.delete(String(pat.value));
      return visit(arm, scope);
    });
    if (!results.length || missing.size) mathFailure(expr, "non-exhaustive match");
    return results;
  }

  expression(expr, env, yes = null, context = null) {
    this.step(expr, this.depth);
    this.depth += 1;
    try {
      return this.infer(expr, env, yes, context);
    } finally {
      this.depth -= 1;
    }
  }

  infer(expr, env, yes, context) {
    switch (expr.kind) {
      case "nat": return MATH_NAT;
      case "bool": return MATH_BOOL;
      case "unit": return MATH_UNIT;
      case "string": return mathType("Vec", MATH_NAT, mathIndex(BigInt(utf8Bytes(expr.value).length)));
      case "name": {
        if (env.has(expr.name)) return env.get(expr.name).type;
        if (this.constantTypes.has(expr.name)) return this.constantTypes.get(expr.name);
        const decl = this.callables.get(expr.name);
        if (decl) return decl.isProperty ? decl.returnType : { kind: "fn_type", params: decl.parameters, result: decl.returnType };
        const ctor = this.constructorType(expr.name);
        if (ctor?.fields.length === 0) return ctor.result;
        mathFailure(expr, `unknown identifier '${expr.name}'`, "name");
        break;
      }
      case "loan_arg": return this.expression(expr.operand, env);
      case "tuple": return { kind: "tuple_type", items: expr.items.map(it => this.expression(it, env)) };
      case "is_expr":
        this.pattern(expr.pattern, this.expression(expr.target, env), yes ?? new Map(env));
        return MATH_BOOL;
      case "if_expr": {
        const thenEnv = this.condition(expr.condition, env, "if condition");
        const left = this.expression(expr.thenExpr, thenEnv, null, context);
        const right = this.expression(expr.elseExpr, env, null, context);
        this.expect(left, right, expr.elseExpr);
        return this.shape(left) ? left : right;
      }
      case "match_expr": {
        const types = this.match(expr, env, (arm, scope) => this.expression(arm.expr, scope, null, context));
        const result = types.find(type => this.shape(type));
        types.forEach((type, i) => this.expect(result, type, expr.arms[i].expr));
        return result;
      }
      case "quantifier":
      case "lambda": {
        const scope = new Map(env);
        expr.params.forEach((param, i) => bindMathType(scope, param, param.type ?? context?.params?.[i]?.type));
        if (expr.kind === "lambda") {
          return { kind: "fn_type", params: expr.params, result: this.value(expr.body, scope, context?.result) };
        }
        const bodyEnv = expr.guard ? this.condition(expr.guard, scope, "guard") : scope;
        this.condition(expr.body, bodyEnv, "quantified proposition");
        return MATH_BOOL;
      }
      case "unary":
      case "binary": {
        const op = expr.op;
        const rule = op === "==>" || op === "<==>" ? { operand: "bool", result: "bool" } : scalarOperator(op);
        const expected = mathType(rule.operand);
        const message = `operator '${op}' requires ${rule.operand}`;
        if (expr.kind === "unary") {
          this.expect(expected, this.expression(expr.operand, env), expr, message);
        } else {
          // Only conjunction exports its true-path names. Implication keeps them local.
          const scope = op === "&&" ? yes ?? new Map(env) : op === "==>" ? new Map(env) : null;
          const left = this.expression(expr.left, env, scope);
          const right = this.expression(expr.right, scope ?? env, op === "&&" ? scope : null);
          if (rule.operand === "same") {
            this.expect(left, right, expr, `operator '${op}' requires operands of matching types`);
          } else {
            this.expect(expected, left, expr, message);
            this.expect(expected, right, expr, message);
          }
        }
        return mathType(rule.result);
      }
      case "range":
        this.expect(MATH_NAT, this.expression(expr.low, env), expr.low);
        this.expect(MATH_NAT, this.expression(expr.high, env), expr.high);
        return null;
      case "index": {
        const receiver = this.expression(expr.target, env);
        this.expression(expr.index, env);
        return receiver?.name === "Vec" ? receiver.args[0] : null;
      }
      case "try_expr": return this.expression(expr.operand, env)?.args?.[0];
      case "member": {
        const receiver = this.expression(expr.object, env);
        if (!this.shape(receiver)) return null;
        const record = this.records.get(receiver.name);
        if (record) {
          const field = record.fields.find(f => f.name === expr.member) ?? record.properties.find(p => p.name === expr.member);
          if (field) return field.type;
        }
        if (receiver.kind === "tuple_type") {
          const index = /^Item([1-9][0-9]*)$/.exec(expr.member);
          if (index && Number(index[1]) <= receiver.items.length) return receiver.items[Number(index[1]) - 1];
        }
        if (receiver.name === "TextBuilder" && expr.member === "Fits") return MATH_BOOL;
        if (receiver.name === "TextBuilder" && expr.member === "Written") return MATH_NAT;
        if (receiver.name === "Vec" && ["ByteLength", "Length"].includes(expr.member)) return MATH_NAT;
        mathFailure(expr, `unknown member '${expr.member}'`, "name");
        break;
      }
      case "with_update": {
        const base = this.expression(expr.base, env);
        const record = this.records.get(base?.name);
        if (this.shape(base) && !record) mathFailure(expr, "'with' update requires a record value");
        let previous = -1;
        for (const update of expr.updates) {
          const index = record?.fields.findIndex(field => field.name === update.field);
          if (index === -1) mathFailure(update, `unknown field '${update.field}' on record '${base.name}'`);
          if (index <= previous) mathFailure(update, "record update fields must appear in declaration order");
          previous = index;
          this.expect(record?.fields[index].type, this.expression(update.value, env), update);
        }
        return base;
      }
      case "call": return this.call(expr, env);
      case "format_string":
        mathFailure(expr, "format template literals may only appear as the argument to TextBuilder.Write");
        break;
      case "generic_application":
        mathFailure(expr, "generic values and generic member receivers require the native compiler", "unsupported");
        break;
      default: mathFailure(expr, `unsupported expression kind '${expr.kind}'`, "unsupported");
    }
  }

  call(expr, env) {
    const { callee, args, typeArgs } = expr;
    const loan = args.find(writableLoan);
    if (loan) mathFailure(loan, "calls with ref or out arguments require the native compiler", "unsupported");
    const name = callee.kind === "name" ? callee.name : callee.member;
    const arity = count => {
      if (args.length !== count) mathFailure(expr, `'${name ?? "function"}' expects ${count} argument(s), got ${args.length}`);
    };
    const argument = (i, expected) => this.value(args[i].value, env, expected);
    if (callee.kind === "member") {
      const receiver = callee.object;
      if (receiver.name === "Nat" && name === "SaturatingSub") {
        if (typeArgs.length || args.some(arg => arg.label !== null || arg.mode !== null)) {
          mathFailure(expr, "Nat.SaturatingSub expects two positional Nat arguments");
        }
        arity(2);
        argument(0, MATH_NAT);
        argument(1, MATH_NAT);
        return MATH_NAT;
      }
      if (name === "Empty" && (receiver.name === "TextBuilder" || receiver.target?.name === "TextBuilder")) {
        arity(0);
        return mathType("TextBuilder", (receiver.typeArgs ?? typeArgs)[0]);
      }
      if (name === "Write") {
        arity(1);
        const builder = this.expression(receiver, env);
        this.expect(mathType("TextBuilder"), builder, receiver);
        const template = args[0].value;
        if (template.kind !== "format_string") mathFailure(template, "TextBuilder.Write argument must be a format template literal");
        for (const hole of template.segments) {
          if (hole.kind === "text") continue;
          const type = this.expression(hole.expr, env);
          if (!INTEGER_FORMATS.has(hole.spec)) mathFailure(hole.expr, `unsupported format specifier '${hole.spec}'`);
          if (hole.spec) this.expect(MATH_NAT, type, hole.expr);
        }
        return builder;
      }
    }
    let params, result, payloadIndex;
    const typeParams = new Map();
    if (callee.kind === "name" && !env.has(name)) {
      const ctor = this.constructorType(name, { args: typeArgs });
      const decl = this.callables.get(name);
      if (decl) {
        params = decl.parameters;
        result = decl.returnType;
        decl.generics.forEach((generic, i) => {
          if (generic.mode === "type") {
            typeParams.set(generic.name, typeArgs.length === decl.generics.length ? typeArgs[i] : null);
          }
        });
      } else if (ctor) {
        params = ctor.fields;
        result = ctor.result;
        payloadIndex = ctor.payloadIndex;
        if (payloadIndex !== undefined) result.args = [...typeArgs];
      } else if (name === "VNil") {
        arity(0);
        return mathType("Vec", typeArgs[0], mathIndex(0n));
      } else if (name === "VCons" || name === "Prepend") {
        arity(2);
        const head = argument(0);
        const tail = argument(1, mathType("Vec", head));
        const length = tail?.args?.[1]?.value;
        return mathType("Vec", head, mathIndex(length == null ? null : length + 1n));
      } else if (name === "FZero" || name === "FSucc") {
        arity(name === "FZero" ? 0 : 1);
        if (name === "FZero" && typeArgs.length !== 1) mathFailure(expr, "FZero<n>() expects 1 index argument");
        const bound = name === "FZero" ? typeArgs[0].value : argument(0, mathType("Fin"))?.args?.[0]?.value;
        return mathType("Fin", mathIndex(bound == null ? null : bound + 1n));
      } else if (name === "At") {
        arity(2);
        const vector = argument(0, mathType("Vec"));
        argument(1, mathType("Fin", vector?.args?.[1]));
        return vector?.args?.[0];
      } else if (name === "old" || name === "final") {
        arity(1);
        return argument(0);
      } else if (name === "unchanged") {
        args.forEach((_, i) => argument(i));
        return MATH_BOOL;
      } else {
        mathFailure(callee, `unknown function '${name}'`, "name");
      }
    } else {
      const fn = this.expression(callee, env);
      if (this.shape(fn) && fn.kind !== "fn_type") mathFailure(callee, "expected a callable value");
      params = fn?.params;
      result = fn?.result;
    }
    if (params) arity(params.length);
    let named = false;
    args.forEach((arg, i) => {
      const param = params?.[i];
      if (arg.label !== null) {
        named = true;
        if (param && arg.label !== param.name) {
          mathFailure(arg, param.name ? `named argument '${arg.label}:' must match '${param.name}' in parameter order` :
            "an unnamed parameter cannot accept an argument label");
        }
      } else if (named) mathFailure(arg, "positional argument cannot follow a named argument");
      if (param && writableLoan(param)) {
        mathFailure(arg, "calls with ref or out arguments require the native compiler", "unsupported");
      }
      // Only substitute direct type parameters. Dependent arguments stay unknown.
      const type = param?.type;
      const actual = argument(i, typeParams.get(type?.name) ?? type);
      if (typeParams.has(type?.name) && !typeParams.get(type.name)) typeParams.set(type.name, actual);
      if (payloadIndex !== undefined) result.args[payloadIndex] ??= actual;
    });
    return typeParams.get(result?.name) ?? result;
  }

  consoleExpression(expr) {
    this.steps = 0;
    this.compared = new WeakMap();
    if (expr.kind === "quantifier") mathFailure(expr, "quantified propositions require proof checking", "unsupported");
    this.expression(expr, new Map());
  }
}

function checkScalarValue(type, value, site, binding) {
  if (type?.kind !== "named_type") return;
  if ((type.name === "Nat" && (typeof value !== "bigint" || value < 0n)) ||
      (type.name === "bool" && typeof value !== "boolean")) {
    throw new HoldFastError("type", site.line, site.column, `expected ${type.name} for ${binding}`);
  }
}

function readLocal(env, name) {
  const local = env.get(name);
  return local?.__kind === "binding" ? local.value : local;
}

function writableLocal(env, { name, site }) {
  if (!env.has(name)) throw new HoldFastError("name", site.line, site.column, `unknown variable '${name}'`);
  const binding = env.get(name);
  if (binding?.__kind !== "binding") {
    throw new HoldFastError("type", site.line, site.column, `cannot assign to immutable binding '${name}'; declare it with 'var' or 'ref'`);
  }
  return binding;
}

function writableLoan({ mode }) {
  return mode === "ref" || mode === "out";
}

class MathElaborator {
  constructor(parsedModule) {
    this.module = parsedModule;
    this.checker = new MathChecker();
    this.records = this.checker.records;
    this.unionConstructors = this.checker.unionConstructors;
    this.callables = this.checker.callables;
    this.constants = new Map();
    this.steps = 0;
  }

  step(site) {
    this.steps += 1;
    if (this.steps > 20000) {
      throw new HoldFastError(
        "limit",
        site ? site.line : 1,
        site ? site.column : 1,
        "mathematical reduction exceeded step limit"
      );
    }
  }

  evalTypeIndex(argNode, env) {
    if (!argNode) return null;
    if (argNode.kind === "nat_index") return argNode.value;
    if (argNode.kind === "named_type") {
      if (env.has(argNode.name)) {
        const indexValue = readLocal(env, argNode.name);
        if (typeof indexValue === "bigint") return indexValue;
      }
      if (this.constants.has(argNode.name)) {
        const indexValue = this.constants.get(argNode.name);
        if (typeof indexValue === "bigint") return indexValue;
      }
    }
    if (argNode.kind === "expr_index") {
      const indexValue = this.evalExpr(argNode.expr, env);
      if (typeof indexValue === "bigint") return indexValue;
    }
    return null;
  }

  matchPattern(pattern, value) {
    if (pattern.kind === "unit_pat") {
      return { matched: value?.__kind === "unit", bindings: new Map() };
    }
    if (pattern.kind === "tuple_pat") {
      if (value?.__kind !== "tuple" || value.items.length !== pattern.items.length) {
        return { matched: false, bindings: new Map() };
      }
      const bindings = new Map();
      for (const [i, item] of pattern.items.entries()) {
        const nestedMatch = this.matchPattern(item, value.items[i]);
        if (!nestedMatch.matched) return { matched: false, bindings: new Map() };
        for (const [name, binding] of nestedMatch.bindings) {
          if (bindings.has(name)) {
            throw new HoldFastError("name", item.site.line, item.site.column, `duplicate pattern binding '${name}'`);
          }
          bindings.set(name, binding);
        }
      }
      return { matched: true, bindings };
    }
    if (pattern.kind === "wildcard") {
      return { matched: true, bindings: new Map() };
    }
    if (pattern.kind === "var_pat") {
      return { matched: true, bindings: new Map([[pattern.name, value]]) };
    }
    if (pattern.kind === "nat_pat") {
      return { matched: value === pattern.value, bindings: new Map() };
    }
    if (pattern.kind === "bool_pat") {
      return { matched: value === pattern.value, bindings: new Map() };
    }
    if (pattern.kind === "ctor_pat") {
      if (pattern.name === "Zero") {
        if (typeof value === "bigint") {
          return { matched: value === 0n, bindings: new Map() };
        }
      }
      if (pattern.name === "Succ") {
        if (typeof value === "bigint") {
          if (value <= 0n || pattern.args.length !== 1) {
            return { matched: false, bindings: new Map() };
          }
          return this.matchPattern(pattern.args[0].pattern, value - 1n);
        }
      }
      if (value && typeof value === "object" && value.__kind === "record") {
        if (value.typeName !== pattern.name) {
          return { matched: false, bindings: new Map() };
        }
        const recordType = this.records.get(pattern.name);
        if (!recordType || pattern.args.length !== recordType.fields.length) {
          throw new HoldFastError(
            "type",
            pattern.site.line,
            pattern.site.column,
            `pattern '${pattern.name}' expects ${recordType ? recordType.fields.length : 0} field(s)`
          );
        }
        const bindings = new Map();
        for (let i = 0; i < pattern.args.length; i += 1) {
          const arg = pattern.args[i];
          const expectedField = recordType.fields[i].name;
          if (arg.label !== null && arg.label !== expectedField) {
            throw new HoldFastError(
              "type",
              pattern.site.line,
              pattern.site.column,
              `field pattern label '${arg.label}' must match '${expectedField}' in declaration order`
            );
          }
          const nestedMatch = this.matchPattern(arg.pattern, value.fields[expectedField]);
          if (!nestedMatch.matched) return { matched: false, bindings: new Map() };
          for (const [bindingName, bindingValue] of nestedMatch.bindings.entries()) bindings.set(bindingName, bindingValue);
        }
        return { matched: true, bindings };
      }
      if (value && typeof value === "object" && value.__kind === "ctor") {
        if (value.name !== pattern.name || value.args.length !== pattern.args.length) {
          return { matched: false, bindings: new Map() };
        }
        const bindings = new Map();
        for (let i = 0; i < pattern.args.length; i += 1) {
          const nestedMatch = this.matchPattern(pattern.args[i].pattern, value.args[i]);
          if (!nestedMatch.matched) return { matched: false, bindings: new Map() };
          for (const [bindingName, bindingValue] of nestedMatch.bindings.entries()) bindings.set(bindingName, bindingValue);
        }
        return { matched: true, bindings };
      }
      return { matched: false, bindings: new Map() };
    }
    return { matched: false, bindings: new Map() };
  }

  evalCondition(expr, env, typeError = "if condition must be bool") {
    if (expr.kind === "binary" && expr.op === "&&") {
      this.step(expr.site);
      if (!this.evalCondition(expr.left, env, "operator '&&' requires bool")) {
        return false;
      }
      return this.evalCondition(expr.right, env, "operator '&&' requires bool");
    }
    if (expr.kind === "is_expr") {
      this.step(expr.site);
      const result = this.matchPattern(expr.pattern, this.evalExpr(expr.target, env));
      if (result.matched) {
        for (const [name, value] of result.bindings) {
          if (env.has(name)) {
            throw new HoldFastError("name", expr.site.line, expr.site.column, `duplicate or invalid local binding '${name}'`);
          }
          env.set(name, value);
        }
      }
      return result.matched;
    }
    const value = this.evalExpr(expr, env);
    if (typeof value !== "boolean") {
      throw new HoldFastError("type", expr.site.line, expr.site.column, typeError);
    }
    return value;
  }

  evalBlock(block, env) {
    if (block.kind === "expr_body") {
      return { returned: true, value: this.evalExpr(block.expr, env) };
    }
    const localEnv = new Map(env);
    for (const stmt of block.statements) {
      if (stmt.kind === "return") {
        return { returned: true, value: this.evalExpr(stmt.value, localEnv) };
      }
      if (stmt.kind === "local") {
        const bindingValue = this.evalExpr(stmt.value, localEnv);
        checkScalarValue(stmt.annotation, bindingValue, stmt.site, stmt.name);
        if (
          bindingValue &&
          bindingValue.__kind === "builder" &&
          bindingValue.capacity === null &&
          stmt.annotation &&
          stmt.annotation.kind === "named_type" &&
          stmt.annotation.name === "TextBuilder" &&
          stmt.annotation.args.length === 1
        ) {
          const capacity = this.evalTypeIndex(stmt.annotation.args[0], localEnv);
          if (capacity !== null) {
            bindingValue.capacity = capacity;
          }
        }
        if (stmt.name !== "_") {
          // A nested block copies the scope but shares the storage of an outer var.
          localEnv.set(stmt.name, stmt.role === "var" ? { __kind: "binding", value: bindingValue } : bindingValue);
        }
        continue;
      }
      if (stmt.kind === "let_pattern") {
        const targetValue = this.evalExpr(stmt.value, localEnv);
        const patternMatch = this.matchPattern(stmt.pattern, targetValue);
        if (!patternMatch.matched) {
          if (stmt.elseBlock) {
            const blockResult = this.evalBlock(stmt.elseBlock, localEnv);
            if (blockResult.returned) return blockResult;
          }
          throw new HoldFastError(
            "type",
            stmt.site.line,
            stmt.site.column,
            "pattern binding did not match and else branch did not return"
          );
        }
        for (const [bindingName, bindingValue] of patternMatch.bindings.entries()) {
          localEnv.set(bindingName, bindingValue);
        }
        continue;
      }
      if (stmt.kind === "if_stmt") {
        const thenEnv = new Map(localEnv);
        if (this.evalCondition(stmt.condition, thenEnv)) {
          const blockResult = this.evalBlock(stmt.thenBranch, thenEnv);
          if (blockResult.returned) return blockResult;
        } else if (stmt.elseBranch) {
          const blockResult = this.evalBlock(stmt.elseBranch, localEnv);
          if (blockResult.returned) return blockResult;
        }
        continue;
      }
      if (stmt.kind === "match_stmt") {
        const scrutinee = this.evalExpr(stmt.scrutinee, localEnv);
        let matchedArm = false;
        for (const arm of stmt.arms) {
          const patternMatch = this.matchPattern(arm.pattern, scrutinee);
          if (patternMatch.matched) {
            matchedArm = true;
            const armEnv = new Map(localEnv);
            for (const [bindingName, bindingValue] of patternMatch.bindings.entries()) armEnv.set(bindingName, bindingValue);
            const blockResult = this.evalBlock(arm.body, armEnv);
            if (blockResult.returned) return blockResult;
            break;
          }
        }
        if (!matchedArm) {
          throw new HoldFastError("type", stmt.site.line, stmt.site.column, "non-exhaustive match");
        }
        continue;
      }
      if (stmt.kind === "foreach_stmt") {
        const loopEnv = new Map(localEnv);
        for (const binding of [stmt.binder, stmt.index]) {
          if (binding && loopEnv.has(binding.text)) {
            throw new HoldFastError("name", binding.site.line, binding.site.column, `duplicate loop binding '${binding.text}'`);
          }
        }
        let vector = null;
        let low = 0n;
        let high;
        if (stmt.range.kind === "range") {
          low = this.evalExpr(stmt.range.low, localEnv);
          high = this.evalExpr(stmt.range.high, localEnv);
          if (typeof low !== "bigint" || typeof high !== "bigint") {
            throw new HoldFastError("type", stmt.site.line, stmt.site.column, "range bounds must be integers");
          }
        } else {
          vector = this.evalExpr(stmt.range, localEnv);
          if (vector?.__kind !== "vec") {
            throw new HoldFastError("unsupported", stmt.site.line, stmt.site.column,
              "the browser previews iteration over ranges and Vec values only");
          }
          high = vector.length;
        }
        for (let cur = low; cur < high; cur += 1n) {
          this.step(stmt.site);
          const value = vector ? vector.items[Number(cur)] : cur;
          loopEnv.set(stmt.binder.text, value);
          if (stmt.index) loopEnv.set(stmt.index.text, cur);
          const blockResult = this.evalBlock(stmt.body, loopEnv);
          if (blockResult.returned) return blockResult;
        }
        continue;
      }
      if (stmt.kind === "while_stmt") {
        while (true) {
          this.step(stmt.site);
          if (!this.evalCondition(stmt.condition, new Map(localEnv), "while condition must be bool")) break;
          const blockResult = this.evalBlock(stmt.body, localEnv);
          if (blockResult.returned) return blockResult;
        }
        continue;
      }
      if (stmt.kind === "open_stmt") {
        const blockResult = this.evalBlock(stmt.body, localEnv);
        if (blockResult.returned) return blockResult;
        continue;
      }
      if (stmt.kind === "assign") {
        if (stmt.target.kind !== "name") {
          throw new HoldFastError("unsupported", stmt.site.line, stmt.site.column,
            "field and indexed assignments require the native compiler");
        }
        const binding = writableLocal(localEnv, stmt.target);
        binding.value = this.evalExpr(stmt.op === "=" ? stmt.value : {
          kind: "binary", op: stmt.op[0], left: stmt.target, right: stmt.value, site: stmt.site,
        }, localEnv);
        continue;
      }
      if (stmt.kind === "expr_stmt") {
        const value = this.evalExpr(stmt.expr, localEnv);
        const callee = stmt.expr.callee;
        if (value?.__kind === "builder" && callee?.member === "Write" && callee.object.kind === "name") {
          writableLocal(localEnv, callee.object).value = value;
        }
      }
    }
    return { returned: false, value: { __kind: "unit" } };
  }

  checkContract(clause, env, message, call = null) {
    const observed = {};
    if (this.evalExpr(clause.expr, env, observed) === true) return;
    const { line, column } = clause.site;
    const detail = observed.op ? ` (${observed.left} ${observed.op} ${observed.right} is false)` : "";
    const error = new HoldFastError("type", line, column, `${message}.\n${clause.text}${detail}`);
    error.clause = clause.role;
    if (call && clause.expr.left?.kind === "name" && typeof observed.right === "bigint") {
      error.failedCall = call;
      error.comparison = { parameter: clause.expr.left.name, op: observed.op, bound: observed.right };
    }
    throw error;
  }

  evalExpr(expr, env, observed = null) {
    if (expr.kind === "binary" && expr.op === "&&") {
      return this.evalCondition(expr, new Map(env));
    }
    this.step(expr.site);
    if (expr.kind === "generic_application") {
      throw new HoldFastError("unsupported", expr.site.line, expr.site.column, "generic values and generic member receivers require the native compiler");
    }
    if (expr.kind === "nat") return boundedNatural(expr.value, expr.site);
    if (expr.kind === "bool") return expr.value;
    if (expr.kind === "string") return expr.value;
    if (expr.kind === "unit") return { __kind: "unit" };
    if (expr.kind === "format_string") {
      throw new HoldFastError(
        "type",
        expr.site.line,
        expr.site.column,
        "format template literals may only appear as the argument to TextBuilder.Write"
      );
    }
    if (expr.kind === "tuple") {
      return { __kind: "tuple", items: expr.items.map((it) => this.evalExpr(it, env)) };
    }
    if (expr.kind === "name") {
      if (env.has(expr.name)) return readLocal(env, expr.name);
      if (this.constants.has(expr.name)) return this.constants.get(expr.name);
      if (this.callables.has(expr.name)) {
        const decl = this.callables.get(expr.name);
        if (decl.isProperty && decl.body) {
          return this.evalBlock(decl.body, new Map(env)).value;
        }
        return { __kind: "callable_ref", decl };
      }
      if (expr.name === "Zero") return 0n;
      if (expr.name === "None") return { __kind: "ctor", name: "None", args: [] };
      if (this.unionConstructors.has(expr.name)) {
        const constructorInfo = this.unionConstructors.get(expr.name);
        if (constructorInfo.fields.length === 0) {
          return { __kind: "ctor", name: expr.name, args: [] };
        }
      }
      throw new HoldFastError(
        "name",
        expr.site.line,
        expr.site.column,
        `unknown identifier '${expr.name}'`
      );
    }
    if (expr.kind === "lambda") {
      const captured = new Map(env);
      return {
        __kind: "closure",
        params: expr.params,
        body: expr.body,
        env: captured,
      };
    }
    if (expr.kind === "quantifier") {
      throw new HoldFastError("unsupported", expr.site.line, expr.site.column, "quantified propositions require proof checking");
    }
    if (expr.kind === "if_expr") {
      const thenEnv = new Map(env);
      return this.evalCondition(expr.condition, thenEnv)
        ? this.evalExpr(expr.thenExpr, thenEnv)
        : this.evalExpr(expr.elseExpr, env);
    }
    if (expr.kind === "is_expr") {
      const targetValue = this.evalExpr(expr.target, env);
      return this.matchPattern(expr.pattern, targetValue).matched;
    }
    if (expr.kind === "match_expr") {
      const scrutinee = this.evalExpr(expr.scrutinee, env);
      for (const arm of expr.arms) {
        const patternMatch = this.matchPattern(arm.pattern, scrutinee);
        if (patternMatch.matched) {
          const armEnv = new Map(env);
          for (const [bindingName, bindingValue] of patternMatch.bindings.entries()) armEnv.set(bindingName, bindingValue);
          return this.evalExpr(arm.expr, armEnv);
        }
      }
      throw new HoldFastError("type", expr.site.line, expr.site.column, "non-exhaustive match");
    }
    if (expr.kind === "with_update") {
      const baseRecord = this.evalExpr(expr.base, env);
      if (!baseRecord || baseRecord.__kind !== "record") {
        throw new HoldFastError(
          "type",
          expr.site.line,
          expr.site.column,
          "'with' update requires a record value"
        );
      }
      const recordType = this.records.get(baseRecord.typeName);
      const newFields = { ...baseRecord.fields };
      let lastFieldIndex = -1;
      for (const update of expr.updates) {
        const fieldIndex = recordType.fields.findIndex((field) => field.name === update.field);
        if (fieldIndex < 0) {
          throw new HoldFastError(
            "type",
            update.site.line,
            update.site.column,
            `unknown field '${update.field}' on record '${baseRecord.typeName}'`
          );
        }
        if (fieldIndex <= lastFieldIndex) {
          throw new HoldFastError(
            "type",
            update.site.line,
            update.site.column,
            `record update fields must appear in declaration order`
          );
        }
        lastFieldIndex = fieldIndex;
        newFields[update.field] = this.evalExpr(update.value, env);
      }
      return { __kind: "record", typeName: baseRecord.typeName, fields: newFields };
    }
    if (expr.kind === "member") {
      const receiver = this.evalExpr(expr.object, env);
      if (expr.member === "ByteLength" && (typeof receiver === "string" || receiver?.__kind === "vec")) {
        return typeof receiver === "string" ? BigInt(utf8Bytes(receiver).length) : receiver.length;
      }
      if (receiver && receiver.__kind === "builder") {
        if (expr.member === "Written") return receiver.written;
        if (expr.member === "Fits") return Boolean(receiver.ok && receiver.written <= receiver.capacity);
        throw new HoldFastError(
          "name",
          expr.site.line,
          expr.site.column,
          `unknown member '${expr.member}'`
        );
      }
      if (receiver && receiver.__kind === "tuple") {
        const itemMatch = /^Item([1-9][0-9]*)$/.exec(expr.member);
        if (itemMatch) {
          const itemIndex = Number(itemMatch[1]) - 1;
          if (itemIndex < receiver.items.length) {
            return receiver.items[itemIndex];
          }
        }
        throw new HoldFastError(
          "name",
          expr.site.line,
          expr.site.column,
          `tuple has no property '${expr.member}'`
        );
      }
      if (receiver && receiver.__kind === "record") {
        if (Object.prototype.hasOwnProperty.call(receiver.fields, expr.member)) {
          return receiver.fields[expr.member];
        }
        const recordType = this.records.get(receiver.typeName);
        if (recordType) {
          const property = recordType.properties.find((candidate) => candidate.name === expr.member);
          if (property) {
            const propertyEnv = new Map(env);
            propertyEnv.set("this", receiver);
            for (const [fieldName, fieldValue] of Object.entries(receiver.fields)) {
              propertyEnv.set(fieldName, fieldValue);
            }
            return this.evalExpr(property.expr, propertyEnv);
          }
        }
      }
      throw new HoldFastError(
        "name",
        expr.site.line,
        expr.site.column,
        `unknown member '${expr.member}'`
      );
    }
    if (expr.kind === "loan_arg") {
      return this.evalExpr(expr.operand, env);
    }
    if (expr.kind === "unary") {
      const operand = this.evalExpr(expr.operand, env);
      if (expr.op === "!") {
        if (typeof operand !== "boolean") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "operator '!' requires bool");
        }
        return !operand;
      }
      if (expr.op === "-") {
        if (typeof operand !== "bigint") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "operator '-' requires integer");
        }
        return -operand;
      }
    }
    if (expr.kind === "binary") {
      const op = expr.op;
      if (op === "==>") {
        const consequent = new Map(env);
        const typeError = "operator '==>' requires bool";
        if (!this.evalCondition(expr.left, consequent, typeError)) {
          return true;
        }
        return this.evalCondition(expr.right, consequent, typeError);
      }
      if (op === "||") {
        const left = this.evalExpr(expr.left, env);
        if (typeof left !== "boolean") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, `operator '${op}' requires bool`);
        }
        if (left) {
          return true;
        }
        const right = this.evalExpr(expr.right, env);
        if (typeof right !== "boolean") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, `operator '${op}' requires bool`);
        }
        return right;
      }
      const left = this.evalExpr(expr.left, env);
      const right = this.evalExpr(expr.right, env);
      if (observed && PURE_COMPARISON_OPERATORS.has(op) && ["boolean", "bigint"].includes(typeof left)) {
        Object.assign(observed, { left, op, right });
      }
      if (op === "<==>") {
        if (typeof left !== "boolean" || typeof right !== "boolean") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "operator '<==>' requires bool");
        }
        return left === right;
      }
      if (op === "==" || op === "!=") {
        if (typeof left !== typeof right) {
          throw new HoldFastError(
            "type",
            expr.site.line,
            expr.site.column,
            `operator '${op}' requires operands of matching types`
          );
        }
        const eq = valuesEqual(left, right, () => this.step(expr.site));
        return op === "==" ? eq : !eq;
      }
      if (typeof left !== "bigint" || typeof right !== "bigint") {
        throw new HoldFastError("type", expr.site.line, expr.site.column, `operator '${op}' requires Nat`);
      }
      if (op === "<") return left < right;
      if (op === "<=") return left <= right;
      if (op === ">") return left > right;
      if (op === ">=") return left >= right;
      if (op === "+") return boundedNatural(left + right, expr.site);
      if (op === "*") return boundedNatural(left * right, expr.site);
      if (NAT_PREMISES.has(op)) {
        const result = natArithmeticResult(op, left, right);
        if (result === null) throw natArithmeticError(op, expr.site);
        return result;
      }
    }
    if (expr.kind === "call") {
      return this.evalCall(expr, env);
    }
    throw new HoldFastError("unsupported", expr.site.line, expr.site.column, `unsupported expression kind '${expr.kind}'`);
  }

  evalCall(expr, env) {
    if (
      expr.callee.kind === "member" &&
      expr.callee.object.kind === "name" &&
      expr.callee.object.name === "Nat" &&
      expr.callee.member === "SaturatingSub"
    ) {
      if (expr.typeArgs.length || expr.args.length !== 2 || expr.args.some(arg => arg.label !== null || arg.mode !== null)) {
        throw new HoldFastError("type", expr.site.line, expr.site.column,
          "Nat.SaturatingSub expects two positional Nat arguments");
      }
      const left = this.evalExpr(expr.args[0].value, env);
      const right = this.evalExpr(expr.args[1].value, env);
      if (typeof left !== "bigint" || typeof right !== "bigint" || left < 0n || right < 0n) {
        throw new HoldFastError("type", expr.site.line, expr.site.column,
          "Nat.SaturatingSub expects two positional Nat arguments");
      }
      return natArithmeticResult(PURE_SATURATING_SUB, left, right);
    }
    if (
      expr.callee.kind === "member" &&
      expr.callee.member === "Empty" &&
      (
        (expr.callee.object.kind === "name" && expr.callee.object.name === "TextBuilder") ||
        (expr.callee.object.kind === "generic_application" &&
          expr.callee.object.target.kind === "name" &&
          expr.callee.object.target.name === "TextBuilder")
      )
    ) {
      if (expr.args.length !== 0) {
        throw new HoldFastError("type", expr.site.line, expr.site.column, "TextBuilder.Empty expects 0 arguments");
      }
      const capacityArguments = expr.callee.object.kind === "generic_application"
        ? expr.callee.object.typeArgs
        : expr.typeArgs;
      if (capacityArguments.length === 0) {
        return { __kind: "builder", capacity: null, written: 0n, ok: true };
      }
      if (capacityArguments.length !== 1) {
        throw new HoldFastError("type", expr.site.line, expr.site.column, "TextBuilder.Empty expects 1 capacity argument");
      }
      const capacity = this.evalTypeIndex(capacityArguments[0], env);
      if (capacity === null) {
        throw new HoldFastError("type", expr.site.line, expr.site.column, "TextBuilder capacity must be a Nat");
      }
      return { __kind: "builder", capacity, written: 0n, ok: true };
    }
    if (expr.callee.kind === "member" && expr.callee.member === "Write") {
      const builder = this.evalExpr(expr.callee.object, env);
      if (builder && builder.__kind === "builder") {
        if (expr.args.length !== 1) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "TextBuilder.Write expects 1 argument");
        }
        const fmtArg = expr.args[0];
        if (fmtArg.value.kind !== "format_string") {
          throw new HoldFastError(
            "type",
            fmtArg.site.line,
            fmtArg.site.column,
            "TextBuilder.Write argument must be a format template literal"
          );
        }
        let addedBytes = 0n;
        for (const seg of fmtArg.value.segments) {
          if (seg.kind === "text") {
            addedBytes += BigInt(utf8Bytes(seg.value).length);
          } else {
            const holeVal = this.evalExpr(seg.expr, env);
            let byteCount;
            if (typeof holeVal === "bigint") {
              if (!INTEGER_FORMATS.has(seg.spec)) {
                throw new HoldFastError("type", seg.expr.site.line, seg.expr.site.column, `unsupported integer format specifier '${seg.spec}'`);
              }
              const radix = /^[xX]/.test(seg.spec) ? 16 : seg.spec === "b" ? 2 : 10;
              if (radix !== 10 && holeVal < 0n) {
                throw new HoldFastError("type", seg.expr.site.line, seg.expr.site.column, "nondecimal formatting requires a non-negative integer");
              }
              byteCount = BigInt(Math.max(Number(seg.spec[1] || 0), holeVal.toString(radix).length));
            } else if (seg.spec) {
              throw new HoldFastError("type", seg.expr.site.line, seg.expr.site.column, `unsupported format specifier '${seg.spec}'`);
            } else if (typeof holeVal === "boolean") byteCount = holeVal ? 4n : 5n;
            else if (typeof holeVal === "string") byteCount = BigInt(utf8Bytes(holeVal).length);
            else if (holeVal?.__kind === "vec") byteCount = holeVal.length;
            else throw new HoldFastError("type", seg.expr.site.line, seg.expr.site.column, "unsupported format hole type");
            addedBytes += byteCount;
          }
        }
        const capacity = builder.capacity ?? 36n;
        const totalWritten = builder.written + addedBytes;
        const fits = builder.ok && totalWritten <= capacity;
        return {
          __kind: "builder",
          capacity,
          written: fits ? totalWritten : builder.written,
          ok: fits,
        };
      }
    }

    if (expr.callee.kind === "name") {
      const name = expr.callee.name;
      if (env.has(name)) return this.invoke(readLocal(env, name), expr, env);
      if (this.callables.has(name)) return this.invokeFunction(this.callables.get(name), expr, env);
      if (name === "Zero") {
        if (expr.args.length !== 0) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "Zero() takes 0 arguments");
        }
        return 0n;
      }
      if (name === "Succ") {
        if (expr.args.length !== 1) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "Succ expects 1 argument");
        }
        const inner = this.evalExpr(expr.args[0].value, env);
        if (typeof inner !== "bigint") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "Succ requires a Nat argument");
        }
        return boundedNatural(inner + 1n, expr.site);
      }
      if (name === "VNil") {
        if (expr.args.length !== 0) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "VNil takes 0 value arguments");
        }
        return { __kind: "vec", items: [], length: 0n };
      }
      if (name === "VCons" || name === "Prepend") {
        if (expr.args.length !== 2) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, `${name} expects 2 arguments`);
        }
        const head = this.evalExpr(expr.args[0].value, env);
        const tail = this.evalExpr(expr.args[1].value, env);
        if (!tail || tail.__kind !== "vec") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, `${name} second argument must be a Vec`);
        }
        return { __kind: "vec", items: [head, ...tail.items], length: tail.length + 1n };
      }
      if (name === "FZero") {
        if (expr.typeArgs.length !== 1 || expr.args.length !== 0) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "FZero<n>() expects 1 index argument");
        }
        const nVal = this.evalTypeIndex(expr.typeArgs[0], env);
        if (nVal === null || nVal < 0n) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "FZero requires a Nat bound");
        }
        return { __kind: "fin", index: 0n, bound: nVal + 1n };
      }
      if (name === "FSucc") {
        if (expr.args.length !== 1) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "FSucc expects 1 Fin argument");
        }
        const inner = this.evalExpr(expr.args[0].value, env);
        if (!inner || inner.__kind !== "fin") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "FSucc requires a Fin argument");
        }
        return { __kind: "fin", index: inner.index + 1n, bound: inner.bound + 1n };
      }
      if (name === "At") {
        if (expr.args.length !== 2) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "At expects (Vec, Fin)");
        }
        const vec = this.evalExpr(expr.args[0].value, env);
        const fin = this.evalExpr(expr.args[1].value, env);
        if (!vec || vec.__kind !== "vec") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "At first argument must be a Vec");
        }
        if (!fin || fin.__kind !== "fin") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "At second argument must be a Fin");
        }
        if (vec.length !== fin.bound || fin.index < 0n || fin.index >= vec.length) {
          throw new HoldFastError(
            "type",
            expr.site.line,
            expr.site.column,
            `Fin<${fin.bound}> index does not match Vec<..., ${vec.length}>`
          );
        }
        return vec.items[Number(fin.index)];
      }
      if (this.records.has(name)) {
        const recordType = this.records.get(name);
        if (expr.args.length !== recordType.fields.length) {
          throw new HoldFastError(
            "type",
            expr.site.line,
            expr.site.column,
            `record '${name}' expects ${recordType.fields.length} argument(s)`
          );
        }
        const fields = {};
        for (let i = 0; i < recordType.fields.length; i += 1) {
          fields[recordType.fields[i].name] = this.evalExpr(expr.args[i].value, env);
        }
        return { __kind: "record", typeName: name, fields };
      }
      if (this.unionConstructors.has(name) || ["Some", "Ok", "Err"].includes(name)) {
        return {
          __kind: "ctor",
          name,
          args: expr.args.map((a) => this.evalExpr(a.value, env)),
        };
      }
      throw new HoldFastError("name", expr.site.line, expr.site.column, `unknown function '${name}'`);
    }
    return this.invoke(this.evalExpr(expr.callee, env), expr, env);
  }

  invoke(calleeValue, expr, env) {
    if (calleeValue?.__kind === "callable_ref") return this.invokeFunction(calleeValue.decl, expr, env);
    if (calleeValue && calleeValue.__kind === "closure") {
      if (expr.args.length !== calleeValue.params.length) {
        throw new HoldFastError("type", expr.site.line, expr.site.column, "lambda argument count mismatch");
      }
      const callEnv = new Map(calleeValue.env);
      for (let i = 0; i < calleeValue.params.length; i += 1) {
        callEnv.set(calleeValue.params[i].name, this.evalExpr(expr.args[i].value, env));
      }
      return this.evalExpr(calleeValue.body, callEnv);
    }
    throw new HoldFastError("unsupported", expr.site.line, expr.site.column, "unsupported call target");
  }

  invokeFunction(decl, expr, env) {
    if (expr.args.length !== decl.parameters.length) {
      throw new HoldFastError(
        "type",
        expr.site.line,
        expr.site.column,
        `'${decl.name}' expects ${decl.parameters.length} argument(s), got ${expr.args.length}`
      );
    }
    const callEnv = new Map();
    const valueGenParams = decl.generics.filter((g) => g.mode !== "type");
    if (expr.typeArgs.length > 0) {
      if (expr.typeArgs.length === decl.generics.length) {
        for (let i = 0; i < decl.generics.length; i += 1) {
          const g = decl.generics[i];
          if (g.mode !== "type") {
            const idxVal = this.evalTypeIndex(expr.typeArgs[i], env);
            if (idxVal !== null) callEnv.set(g.name, idxVal);
          }
        }
      } else if (expr.typeArgs.length === valueGenParams.length) {
        for (let i = 0; i < valueGenParams.length; i += 1) {
          const idxVal = this.evalTypeIndex(expr.typeArgs[i], env);
          if (idxVal !== null) callEnv.set(valueGenParams[i].name, idxVal);
        }
      }
    }
    for (let i = 0; i < decl.parameters.length; i += 1) {
      const param = decl.parameters[i];
      const arg = expr.args[i];
      if (writableLoan(param) || writableLoan(arg)) {
        throw new HoldFastError("unsupported", arg.site.line, arg.site.column,
          "calls with ref or out arguments require the native compiler");
      }
      const argumentValue = this.evalExpr(arg.value, env);
      checkScalarValue(param.type, argumentValue, arg.site, param.name);
      if (
        param.type &&
        param.type.kind === "named_type" &&
        param.type.name === "Vec" &&
        param.type.args.length === 2
      ) {
        if (!argumentValue || argumentValue.__kind !== "vec") {
          throw new HoldFastError("type", arg.site.line, arg.site.column, `expected Vec argument for '${param.name}'`);
        }
        const lengthArgument = param.type.args[1];
        if (lengthArgument.kind === "named_type" && !callEnv.has(lengthArgument.name)) {
          callEnv.set(lengthArgument.name, argumentValue.length);
        } else {
          const expectedLength = this.evalTypeIndex(lengthArgument, callEnv);
          if (expectedLength !== null && argumentValue.length !== expectedLength) {
            throw new HoldFastError(
              "type",
              arg.site.line,
              arg.site.column,
              `Vec length mismatch: expected ${expectedLength}, got ${argumentValue.length}`
            );
          }
        }
      }
      callEnv.set(param.name, argumentValue);
    }
    for (const precondition of decl.contracts.requires) {
      this.checkContract(precondition, callEnv, `precondition of '${decl.name}' failed`, expr);
    }
    if (!decl.body) {
      throw new HoldFastError("unsupported", expr.site.line, expr.site.column, `'${decl.name}' has no body to evaluate`);
    }
    const blockResult = this.evalBlock(decl.body, callEnv);
    const returnValue = blockResult.value;
    this.checkReturnValueType(decl, returnValue, callEnv);
    for (const postcondition of decl.contracts.ensures) {
      if (containsQuantifier(postcondition.expr)) continue;
      const postconditionEnv = new Map(callEnv);
      postconditionEnv.set("result", returnValue);
      this.checkContract(postcondition, postconditionEnv, `postcondition '${postcondition.role}' of '${decl.name}' failed`);
    }
    return returnValue;
  }

  checkReturnValueType(decl, returnValue, env) {
    const returnType = decl.returnType;
    if (!returnType || returnType.kind !== "named_type") return;
    checkScalarValue(returnType, returnValue, decl.site, `return value of '${decl.name}'`);
    if (returnType.name === "Vec" && returnType.args.length === 2) {
      if (typeof returnValue === "string") {
        const utf8Length = BigInt(utf8Bytes(returnValue).length);
        const expectedLength = this.evalTypeIndex(returnType.args[1], env);
        if (expectedLength !== null && utf8Length !== expectedLength) {
          throw new HoldFastError(
            "type",
            decl.site.line,
            decl.site.column,
            `Vec length mismatch in '${decl.name}': expected ${expectedLength}, got ${utf8Length}`
          );
        }
        return;
      }
      if (!returnValue || returnValue.__kind !== "vec") {
        throw new HoldFastError("type", decl.site.line, decl.site.column, `expected Vec return value in '${decl.name}'`);
      }
      const expectedLength = this.evalTypeIndex(returnType.args[1], env);
      if (expectedLength !== null && returnValue.length !== expectedLength) {
        throw new HoldFastError(
          "type",
          decl.site.line,
          decl.site.column,
          `Vec length mismatch in '${decl.name}': expected ${expectedLength}, got ${returnValue.length}`
        );
      }
    }
  }

  checkProofBlock(proof, env) {
    if (!proof) return;
    for (const step of proof.steps) {
      if (step.kind === "assert") {
        const propositionValue = this.evalExpr(step.prop, env);
        if (propositionValue !== true) {
          throw new HoldFastError("type", step.site.line, step.site.column, "proof assertion failed");
        }
      }
    }
  }

  elaborate() {
    const uncheckedClaims = [];
    for (const decl of this.module.declarations) {
      this.checker.declaration(decl);
      if (decl.kind === "constant") {
        const value = this.evalExpr(decl.value, new Map());
        checkScalarValue(decl.valueType, value, decl.site, decl.name);
        this.constants.set(decl.name, value);
      } else if (decl.contracts) {
        if (decl.kind === "lemma" || decl.proof || decl.contracts.ensures.length) {
          uncheckedClaims.push({ name: decl.name, ...decl.site });
        }
        // Reduce only closed bodies and claims. Never invent arguments or assume a precondition.
        if (decl.parameters.length || decl.generics.length || decl.contracts.requires.length) continue;
        const env = new Map();
        if (decl.body) {
          const { value } = this.evalBlock(decl.body, env);
          this.checkReturnValueType(decl, value, env);
          env.set("result", value);
        }
        if (!containsQuantifier(decl.contracts) && !containsQuantifier(decl.proof)) {
          this.checkProofBlock(decl.proof, env);
          for (const postcondition of decl.contracts.ensures) {
            this.checkContract(postcondition, env, `closed assertion in '${decl.name}' is false`);
          }
        }
      }
    }
    const findings = [];
    for (const binder of this.module.genericTypeBinders) {
      if (!isPascalCase(binder.text)) {
        findings.push({
          code: "HOLDFAST105",
          message: `generic type parameter '${binder.text}' should use PascalCase (for example T or TValue); value indices remain camelCase`,
          line: binder.site.line,
          column: binder.site.column,
        });
      }
    }
    findings.sort((a, b) => a.line - b.line || a.column - b.column);

    return { module: this.module.name, findings, uncheckedClaims };
  }
}

function containsQuantifier(value) {
  return value !== null && typeof value === "object" &&
    (value.kind === "quantifier" || Object.values(value).some(containsQuantifier));
}

function consoleFunctions(elaborator) {
  const scalar = type => type.kind === "named_type" && !type.args.length && ["Nat", "bool"].includes(type.name);
  const functions = [];
  for (const decl of elaborator.callables.values()) {
    if (decl.visibility !== "public" || !decl.body || decl.isProperty || decl.generics.length ||
        MATH_BUILTINS.has(decl.name) || elaborator.unionConstructors.has(decl.name) ||
        elaborator.records.has(decl.name) || !scalar(decl.returnType) ||
        !decl.parameters.every(p => ["value", "const"].includes(p.mode) && scalar(p.type))) continue;
    functions.push({
      name: decl.name,
      result: decl.returnType.name,
      hasPreconditions: decl.contracts.requires.length > 0,
      parameterNames: decl.parameters.map(p => p.name),
      parameterTypes: decl.parameters.map(p => p.type.name),
    });
  }
  return functions;
}

function directConsoleCall(functions, expression) {
  if (!functions.size || utf8Bytes(expression).length > MAX_CONSOLE_EXPRESSION_BYTES) return null;
  try {
    const parser = new PureParser(tokenizePureSource(expression, { allowSemicolon: false }));
    const call = parser.parseExpression();
    if (parser.current.kind !== "eof" || call.kind !== "call") return null;
    const signature = functions.get(call.value);
    if (!signature || call.children.length !== signature.parameterNames.length) return null;
    checkPureCallArguments(call, signature);
    const literal = call.children.every(arg => arg.kind === "nat" || arg.kind === "bool");
    if (literal && call.children.some((arg, i) => arg.kind !== signature.parameterTypes[i].toLowerCase())) return null;
    return { call, signature, literal };
  } catch (error) {
    // The free-form expression may still be incomplete or require the wider parser.
    if (error instanceof HoldFastError || error instanceof RangeError) return null;
    throw error;
  }
}

let cachedBrowserCompilation = null;

function compileBrowserModule(sourceText, sourceHash) {
  if (cachedBrowserCompilation?.sourceText === sourceText) return cachedBrowserCompilation;
  let elaborator;
  let mathAnalysis;
  let error;
  try {
    const syntax = parseMathSyntax(sourceText);
    if (syntax.error) throw syntax.error;
    elaborator = new MathElaborator(syntax.module);
    mathAnalysis = elaborator.elaborate();
  } catch (err) {
    error = err;
  }

  let pureTranslation;
  let editorServices = false;
  try {
    pureTranslation = translatePureSource(sourceText, true, { sourceHash });
    editorServices = !error;
  } catch (pureError) {
    const outsideEditorScope = pureError instanceof HoldFastError &&
      (pureError.kind === "syntax" || pureError.kind === "unsupported" || MATH_BUILTINS.has(pureError.unresolvedName));
    if (!outsideEditorScope) {
      if (!error || (pureError.counterexample && error.kind === pureError.kind && error.line === pureError.line
          && error.column === pureError.column && error.message === NAT_PREMISES.get(pureError.operation.value))) {
        error = pureError;
      }
      editorServices = pureError instanceof HoldFastError && ["name", "type"].includes(pureError.kind) && pureError.kind === error.kind;
    }
  }
  const result = error
    ? formatErrorPayload(sourceHash, error)
    : {
        ok: true,
        sourceHash,
        ...mathAnalysis,
        consoleFunctions: consoleFunctions(elaborator),
        sourceStatus: pureTranslation ? "pure-translation" : "evaluation-preview",
        gallina: pureTranslation?.gallina ?? null,
      };
  cachedBrowserCompilation = { sourceText, result, editorServices, elaborator, facts: pureTranslation?.facts };
  return cachedBrowserCompilation;
}

function checkedContractInput(compiled, call, { parameter, op, bound }, valueType) {
  if (call.typeArgs.length || call.args.some(arg => arg.mode || !["nat", "bool"].includes(arg.value.kind))) return null;
  const fn = compiled.result.consoleFunctions.find(item => item.name === call.callee.name);
  const index = fn?.parameterNames.indexOf(parameter) ?? -1;
  if (index < 0 || fn.parameterTypes[index] !== "Nat") return null;
  let replacement = bound;
  if (op === "<") replacement = bound - 1n;
  if (op === ">") replacement = bound + 1n;
  if (op === "!=") replacement = bound === 0n ? 1n : 0n;
  if (replacement < 0n || replacement > MAX_NAT_VALUE) return null;
  const values = call.args.map(arg => arg.value.value);
  values[index] = replacement;
  const expression = `${fn.name}(${values.join(", ")})`;
  try {
    // Replay the entire call on the remaining budget, including every other requirement.
    evaluateMathExpression(compiled, expression, valueType, false);
    return { expression, valueType };
  } catch {
    return null;
  }
}

function evaluateMathExpression(compiled, expressionText, valueType, suggest = true) {
  const { elaborator } = compiled;
  validateConsoleExpression(expressionText, valueType);
  let expr;
  try {
    const tokens = tokenizeMathSource(expressionText, { allowSemicolon: false });
    if (tokens.length === 1) {
      throw new HoldFastError("syntax", 1, 1, "expected an expression");
    }
    const parser = new MathParser(tokens);
    expr = parser.parseExpression();
    if (parser.current.kind !== "eof") {
      throw new HoldFastError(
        "syntax",
        parser.current.site.line,
        parser.current.site.column,
        `unexpected '${parser.current.text}' after expression`
      );
    }
    elaborator.checker.consoleExpression(expr);
    const value = elaborator.evalExpr(expr, new Map());
    const actualType = typeof value === "boolean" ? "bool" : typeof value === "bigint" && value >= 0n ? "Nat" : "other";
    if (actualType !== valueType) {
      throw new HoldFastError(
        "type",
        1,
        1,
        `expression reduced to ${actualType}, expected ${valueType}`
      );
    }
    return {
      valueType,
      value: typeof value === "boolean" ? (value ? "true" : "false") : value.toString(),
    };
  } catch (err) {
    if (err instanceof HoldFastError && err.clause) {
      if (suggest && err.failedCall && err.failedCall === expr) {
        err.correction = checkedContractInput(compiled, expr, err.comparison, valueType);
      }
      throw err;
    }
    if (err instanceof HoldFastError) {
      throw new HoldFastError(err.kind, err.line, err.column, `expression: ${err.message}`);
    }
    throw err;
  }
}

const browserSessions = new Map();
let browserSessionCounter = 0;

function formatErrorPayload(sourceHash, error) {
  const kind = error instanceof HoldFastError ? error.kind : "internal";
  const line = error instanceof HoldFastError ? error.line : 1;
  const column = error instanceof HoldFastError ? error.column : 1;
  const message = error instanceof HoldFastError ? error.message : String(error);
  return {
    ok: false,
    sourceHash,
    error: {
      kind, message, line, column,
      ...(error?.counterexample && { counterexample: error.counterexample }),
      ...(error?.clause && { clause: error.clause }),
      ...(error?.correction && { correction: error.correction }),
    },
  };
}

export async function browserApi(path, body) {
  if (path === "/api/session") {
    browserSessionCounter += 1;
    const sessionId = `browser-session-${browserSessionCounter}`;
    browserSessions.set(sessionId, new BrowserLspSession());
    return { session: sessionId };
  }
  if (path === "/api/close") {
    if (body && body.session) {
      browserSessions.delete(body.session);
    }
    return { closed: true };
  }
  if (path === "/api/lsp") {
    const session = browserSessions.get(body.session);
    if (!session) {
      throw new Error("LSP session expired");
    }
    return { messages: session.handle(body.message) };
  }
  const sourceText = typeof body.source === "string" ? body.source : "";
  const sourceHash = await sha256Hex(sourceText);

  if (path === "/api/compile" || path === "/api/evaluate") {
    const compiled = compileBrowserModule(sourceText, sourceHash);
    if (path === "/api/compile") {
      return { ...compiled.result, editorServices: compiled.editorServices };
    }
    if (!compiled.result.ok) return { ...compiled.result };
    try {
      compiled.elaborator.steps = 0;
      const evaluation = evaluateMathExpression(compiled, body.expression, body.valueType);
      return { ok: true, sourceHash, ...evaluation };
    } catch (err) {
      return formatErrorPayload(sourceHash, err);
    }
  }

  if (path === "/api/authoring") {
    try {
      const { candidate: bindingPreview, insertions } = previewPureBindings(sourceText);
      const findings = lintPureSource(bindingPreview);
      let line = 0;
      let count = 0;
      for (const finding of findings) {
        if (line !== finding.line) {
          line = finding.line;
          count = 0;
        }
        const columns = insertions.get(line);
        while (columns && count < columns.length && columns[count] < finding.column) count += 1;
        finding.column -= count * "let ".length;
      }
      return {
        ok: true,
        sourceHash,
        findings,
        bindingPreview,
      };
    } catch (authoringError) {
      return formatErrorPayload(sourceHash, authoringError);
    }
  }

  throw new Error(`Unknown API endpoint: ${path}`);
}

export function createTicketTracker(isCurrentSnapshot = () => true) {
  const latestTickets = Object.create(null);
  return {
    next(operation) {
      latestTickets[operation] = (latestTickets[operation] || 0) + 1;
      return latestTickets[operation];
    },
    invalidate(...operations) {
      for (const operation of operations) {
        latestTickets[operation] = (latestTickets[operation] || 0) + 1;
      }
    },
    isCurrent(operation, ticket, captured = null) {
      if ((latestTickets[operation] || 0) !== ticket) return false;
      return captured === null ? true : isCurrentSnapshot(captured);
    },
  };
}

async function loadMonacoAssets() {
  if (!document.getElementById("holdfast-app")?.hasAttribute("data-monaco")) {
    throw new Error("The verified Monaco bundle is unavailable.");
  }
  const stylesheet = document.createElement("link");
  stylesheet.rel = "stylesheet";
  stylesheet.href = new URL("./monaco/editor.css", import.meta.url).href;
  const stylesReady = new Promise((resolve, reject) => {
    stylesheet.onload = resolve;
    stylesheet.onerror = () => reject(new Error("Monaco styles could not be loaded."));
    document.head.append(stylesheet);
  });
  window.MonacoEnvironment = {
    getWorker(_module, label) {
      return new Worker(new URL("./monaco/worker.js", import.meta.url), { type: "module", name: label });
    },
  };
  let loadTimeoutId;
  try {
    const timeout = new Promise((_, reject) => {
      loadTimeoutId = setTimeout(() => reject(new Error("Monaco assets took too long to load.")), 15000);
    });
    const [editor] = await Promise.race([
      Promise.all([import("./monaco/editor.js"), stylesReady]),
      timeout,
    ]);
    return editor;
  } catch (error) {
    stylesheet.remove();
    throw error;
  } finally {
    clearTimeout(loadTimeoutId);
  }
}

export function initPlaygroundUi(loadMonaco = loadMonacoAssets) {
  const $ = (id) => document.getElementById(id);
  let monaco = null;
  const topbar = document.querySelector(".topbar");
  if (topbar) {
    new ResizeObserver(() => {
      document.documentElement.style.setProperty("--topbar-height", `${topbar.offsetHeight}px`);
      document.documentElement.style.scrollPaddingTop = "var(--topbar-height)";
    }).observe(topbar);
  }
  if (location.hash === "#argument-modes") {
    const argumentModes = $("argument-modes");
    if (argumentModes) argumentModes.open = true;
  }

  const requestedExample = new URLSearchParams(location.search).get("example");
  const initialExampleName = Object.hasOwn(EXAMPLES, requestedExample) ? requestedExample : "squares";
  const initialExample = EXAMPLES[initialExampleName];
  const state = {
    exampleName: initialExampleName,
    text: initialExample.source,
    version: 1,
    model: null,
    editor: null,
    sessionId: null,
    connected: false,
    connectionGeneration: 0,
    compilerGeneration: null,
    compilerWatchTimer: null,
    checkedAssertions: null,
    consoleFunctions: new Map(),
    automaticExpression: initialExample.expression,
    resultTypeOverride: false,
    lspDocumentOpen: false,
    syncedDocumentVersion: 0,
    connectionReady: null,
    lspQueue: Promise.resolve(),
    lspRequestId: 0,
    sourceCheckTimer: null,
    gallina: "",
    bindingRepair: null,
    bindingPreview: null,
    outlineSnapshot: null,
    lastBufferEdit: null,
    inspectionPending: false,
    inspectionSelectionKey: "",
    editorServices: null,
    pendingDraft: null,
    downloaded: null,
  };
  const tickets = createTicketTracker(isCurrentSnapshot);

  let accessToken = new URLSearchParams(location.hash.slice(1)).get("token") || "";
  try {
    if (accessToken) sessionStorage.setItem("holdfast-playground-token", accessToken);
    else accessToken = sessionStorage.getItem("holdfast-playground-token") || "";
  } catch {
    /* Launch fragments work without tab storage. */
  }
  if (location.hash && location.hash.includes("token=")) {
    history.replaceState(null, "", location.pathname + location.search);
  }

  if ($("workspace-mode")) {
    $("workspace-mode").textContent = accessToken ? "Local compiler" : "Browser";
  }
  $("source-fallback").value = state.text;
  $("examples").value = initialExampleName;
  $("expression").value = initialExample.expression;
  $("value-type").value = initialExample.valueType;

  function setConnectionStatus(message, failed = false) {
    $("connection-label").textContent = message;
    const dotClass = `status-dot${failed ? " failed" : state.connected ? " connected" : ""}`;
    $("connection-dot").className = dotClass;
    if ($("topbar-dot")) {
      $("topbar-dot").className = dotClass;
    }
    $("reconnect-button").hidden = !failed;
  }

  function setActivity(message) {
    $("activity-label").textContent = message;
  }

  function canCheckStyle() {
    return state.connected && (state.editorServices === true || state.bindingRepair !== null);
  }

  function updateEditorServiceControls() {
    const available = state.connected && state.editorServices === true;
    $("service-notice").hidden = !(state.connected && state.editorServices === false);
    $("feature-notes").hidden = !available || !state.editor;
    $("format-button").disabled = !available;
    $("check-authoring").disabled = !canCheckStyle();
    if ($("quick-check-style")) {
      $("quick-check-style").disabled = !canCheckStyle();
    }
    $("refresh-outline").disabled = !available;
    $("inspect-symbol").disabled = !available;
    $("show-hints").disabled = !available || !state.editor;
    $("show-semantics").disabled = !state.editor;
    state.editor?.updateOptions({
      inlayHints: { enabled: available && $("show-hints").checked ? "on" : "off" },
      "semanticHighlighting.enabled": Boolean(state.editor && $("show-semantics").checked),
    });
  }

  function invalidateEditorServices() {
    tickets.invalidate("analysis");
    state.editorServices = null;
    state.bindingRepair = null;
    setConsoleFunctions();
    clearAuthoring("Checking whether style tools support the current source…");
    clearInspection("Checking whether symbol inspection supports the current source…");
    updateEditorServiceControls();
  }

  function clearCompilation(message) {
    tickets.invalidate("compile");
    state.gallina = "";
    $("copy-output").disabled = true;
    $("download-output").disabled = true;
    $("compile-button").disabled = false;
    $("gallina-output").textContent = "";
    $("compile-summary").textContent = message;
  }

  function element(tag, className, text) {
    const node = document.createElement(tag);
    if (className) node.className = className;
    if (text !== undefined) node.textContent = text;
    return node;
  }

  async function requestApi(path, body, { keepalive = false } = {}) {
    if (!accessToken) {
      return browserApi(path, body);
    }
    const controller = new AbortController();
    const requestTimeoutId = setTimeout(() => controller.abort(), 15000);
    try {
      const response = await fetch(path, {
        method: "POST",
        headers: {
          "Content-Type": "application/json",
          Authorization: `Bearer ${accessToken}`,
        },
        body: JSON.stringify(body),
        credentials: "omit",
        cache: "no-store",
        redirect: "error",
        signal: controller.signal,
        keepalive,
      });
      const data = await response.json();
      if (!response.ok) {
        throw new Error(
          typeof data.error === "string"
            ? data.error
            : `Local service returned HTTP ${response.status}.`
        );
      }
      if ((path === "/api/compile" || path === "/api/evaluate") &&
          response.headers.get("X-HoldFast-Compiler-Generation") !== state.compilerGeneration) {
        throw new Error("The compiler response belongs to another dependency generation.");
      }
      return data;
    } catch (error) {
      if (error.name === "AbortError") {
        throw new Error(
          "The local service timed out. Reconnect if language services stopped responding."
        );
      }
      throw error;
    } finally {
      clearTimeout(requestTimeoutId);
    }
  }

  function captureSnapshot() {
    return { text: state.text, version: state.version, connectionGeneration: state.connectionGeneration };
  }

  function isCurrentSnapshot(captured) {
    return (
      captured.version === state.version &&
      captured.text === state.text &&
      captured.connectionGeneration === state.connectionGeneration
    );
  }

  function showUncheckedProofs(claims) {
    $("proof-notice").hidden = $("unchecked-proofs").hidden = !claims.length;
    $("review-proofs").textContent = `View ${claims.length} unchecked proof${claims.length === 1 ? "" : "s"}`;
    const captured = captureSnapshot();
    $("proof-sites").replaceChildren(...claims.map(({ name, line, column }) => {
      const button = element("button", "diagnostic-item advisory-item");
      button.type = "button";
      button.append(
        element("span", "diagnostic-site", `Line ${line}, column ${column}`),
        element("span", "diagnostic-message", name)
      );
      button.addEventListener("click", () => {
        if (!isCurrentSnapshot(captured)) return;
        revealSource({
          start: compilerPositionToLsp(line, column),
          end: compilerPositionToLsp(line, column + name.length),
        });
      });
      return button;
    }));
  }

  function clearDiagnostics(message = "Checking the current source…", label = "Checking") {
    showUncheckedProofs([]);
    $("problem-count").hidden = true;
    $("diagnostic-source").textContent = label;
    $("diagnostics").replaceChildren(element("p", "muted-message", message));
    if (state.model && monaco) {
      monaco.editor.setModelMarkers(state.model, "holdfast", []);
    }
  }

  function publishDiagnostics(diagnostics, result = null) {
    const preview = result?.sourceStatus === "evaluation-preview";
    const claims = preview ? result.uncheckedClaims : [];
    showUncheckedProofs(claims);
    const warningCount = diagnostics.filter((diagnostic) => diagnostic.severity === 2).length;
    const errorCount = diagnostics.length - warningCount;
    $("diagnostic-source").textContent = preview ? "Browser preview" : accessToken ? "Local compiler" : "Browser compiler";
    $("problem-count").textContent = String(diagnostics.length + claims.length);
    $("problem-count").hidden = !diagnostics.length && !claims.length;
    $("problem-count").classList.toggle("has-errors", errorCount > 0);
    if (state.model && monaco) {
      monaco.editor.setModelMarkers(
        state.model,
        "holdfast",
        diagnostics.map((diagnostic) => ({
          ...lspRangeToMonaco(diagnostic.range),
          message: diagnostic.message,
          severity:
            diagnostic.severity === 2
              ? monaco.MarkerSeverity.Warning
              : monaco.MarkerSeverity.Error,
          source: diagnostic.source || "HoldFast compiler",
          code: diagnostic.code,
        }))
      );
    }
    if (!diagnostics.length && !claims.length) {
      const clean = element(
        "div",
        "diagnostic-clean",
        preview ? "Browser evaluation preview" : "Source check passed"
      );
      clean.append(
        element(
          "small",
          "",
          preview ? "Try a sample expression in the Console." : "Compile to view the generated Gallina."
        )
      );
      $("diagnostics").replaceChildren(clean);
      setActivity(preview ? "Browser evaluation preview ready" : "Source check passed");
      return;
    }
    $("diagnostics").replaceChildren(
      ...diagnostics.map((diagnostic) => {
        const item = element("button", "diagnostic-item");
        item.type = "button";
        const severity = diagnostic.severity === 2 ? "Warning" : "Error";
        const code = diagnostic.code ? ` ${diagnostic.code}` : "";
        item.append(
          element(
            "span",
            "diagnostic-site",
            `${severity}${code} · Line ${diagnostic.range.start.line + 1}, column ${diagnostic.range.start.character + 1}`
          )
        );
        item.append(element("span", "diagnostic-message", diagnostic.message));
        if (diagnostic.removedBranchFacts?.length) {
          item.append(element("span", "diagnostic-history", [
            "Branch facts lost since the previous successful check",
            ...diagnostic.removedBranchFacts,
          ].join("\n")));
        }
        item.addEventListener("click", () => revealSource(diagnostic.range));
        return item;
      })
    );
    const counts = [];
    if (errorCount) counts.push(`${errorCount} error${errorCount === 1 ? "" : "s"}`);
    if (warningCount) counts.push(`${warningCount} warning${warningCount === 1 ? "" : "s"}`);
    if (claims.length) counts.push(`${claims.length} unchecked proof${claims.length === 1 ? "" : "s"}`);
    setActivity(counts.join(", "));
  }

  function removedBranchFacts(goal, error, captured) {
    const previous = state.checkedAssertions;
    if (!previous || !Array.isArray(goal.branchFacts)) return [];
    const assertion = previous.assertions.find(({ line, column, expected }) =>
      line === error.line && column === error.column && expected === goal.expected
    );
    if (!assertion) return [];

    const before = previous.text.split(/\r\n|\n|\r/);
    const after = captured.text.split(/\r\n|\n|\r/);
    if (before.length !== after.length) return [];
    const guardLine = before.findIndex((line, index) => line !== after[index]);
    const guard = /^\s*if\s*\(.*\)\s*\{?\s*$/;
    if (guardLine < 0 || guardLine >= error.line - 1 ||
        !guard.test(before[guardLine]) || !guard.test(after[guardLine]) ||
        before.some((line, index) => index !== guardLine && line !== after[index])) return [];
    const current = new Set(goal.branchFacts);
    return assertion.branchFacts.filter((fact) => !current.has(fact));
  }

  function showCompilerDiagnostics(result, captured) {
    if (!isCurrentSnapshot(captured)) return;
    if (result.ok) {
      state.checkedAssertions = result.checkedAssertions?.length
        ? { text: captured.text, assertions: result.checkedAssertions }
        : null;
    }
    const error = result.error;
    const position = error ? compilerPositionToLsp(error.line, error.column) : null;
    if (error && (result.goals || result.assertionGoal)) {
      const diagnostics = (result.goals || []).map((goal) => ({
        range: {
          start: compilerPositionToLsp(goal.line, goal.column),
          end: compilerPositionToLsp(goal.line, goal.column + goal.name.length),
        },
        severity: 1,
        message: `${goal.name} (${goal.status}): ${goal.expected || "expected type unavailable"}. ${goal.context}`,
        source: "HoldFast elaborator",
      }));
      if (result.assertionGoal) {
        const goal = result.assertionGoal;
        const line = captured.text.split(/\r\n|\n|\r/)[position.line];
        const assertionToken = /^(?:assert|==|[<>]=?)/.exec(line.slice(position.character))?.[0];
        diagnostics.unshift({
          range: { start: position, end: { ...position, character: position.character + (assertionToken?.length ?? 0) } },
          severity: 1,
          message: `Assertion (${goal.status}): ${goal.expected}. ${goal.context}\n${error.message}`,
          source: "HoldFast elaborator",
          removedBranchFacts: removedBranchFacts(goal, error, captured),
        });
      } else if (error.kind !== "open-goals") {
        diagnostics.unshift({ range: { start: position, end: position }, severity: 1,
          message: errorText(error), source: "HoldFast compiler" });
      }
      publishDiagnostics(diagnostics, result);
      return;
    }
    const findings = result.ok ? result.findings : [];
    if (!Array.isArray(findings)) {
      throw new Error("The compiler returned incomplete lint findings.");
    }
    publishDiagnostics(
      error
        ? [
            {
              range: { start: position, end: position },
              severity: 1,
              message: errorText(error),
              source: "HoldFast compiler",
            },
          ]
        : findings.map((finding) => {
            const start = compilerPositionToLsp(finding.line, finding.column);
            return {
              range: { start, end: start },
              severity: 2,
              message: finding.message,
              code: finding.code,
              source: "HoldFast lint",
            };
          }),
      result
    );
    if (!accessToken && error?.counterexample) {
      const replay = element("button", "button button-primary try-counterexample", "Try this input");
      replay.type = "button";
      replay.addEventListener("click", () => {
        if (!isCurrentSnapshot(captured)) return;
        setConsoleExpression(error.counterexample);
        clearEvaluation("Repair the source, then select Run to try this input.");
        selectTab("console");
        $("expression").focus();
      });
      $("diagnostics").append(replay);
    }
  }

  async function sendLspMessage(sessionId, message) {
    const response = await requestApi("/api/lsp", { session: sessionId, message });
    if (!Array.isArray(response.messages)) {
      throw new Error("The language server returned an invalid response.");
    }
    if (!("id" in message)) return undefined;
    const reply = response.messages.find((item) => item.id === message.id && "jsonrpc" in item);
    if (!reply) throw new Error("The language server returned no correlated reply.");
    if (reply.error) {
      const error = new Error(
        reply.error.message || "The language server refused this request."
      );
      error.lspCode = reply.error.code;
      throw error;
    }
    return reply.result;
  }

  async function closeSession(sessionId, options = {}) {
    try {
      await requestApi("/api/close", { session: sessionId }, options);
    } catch {
      /* The server expires sessions after failed close requests. */
    }
  }

  function enqueueLspOperation(operation) {
    const result = state.lspQueue.then(operation);
    state.lspQueue = result.catch(() => undefined);
    return result;
  }

  function markDisconnected(error, connectionGeneration) {
    if (connectionGeneration !== state.connectionGeneration) return;
    state.connectionGeneration++;
    clearTimeout(state.compilerWatchTimer);
    state.connected = false;
    state.checkedAssertions = null;
    invalidateEditorServices();
    const message = error.message || "The playground connection closed. Select Reconnect to retry.";
    clearCompilation(message);
    clearEvaluation(message);
    setConnectionStatus(message, true);
    clearDiagnostics(message, "Unavailable");
    clearAuthoring(message);
    clearInspection(message);
  }

  async function fetchCompilerGeneration() {
    const result = await requestApi("/api/compiler-generation", {});
    if (result.current !== true || !/^[a-f0-9]{64}$/.test(result.generation)) {
      throw new Error("Compiler dependencies changed. Restart the local playground.");
    }
    return result.generation;
  }

  function watchCompilerGeneration(connectionGeneration) {
    state.compilerWatchTimer = setTimeout(async () => {
      try {
        const reportedGeneration = await fetchCompilerGeneration();
        if (connectionGeneration !== state.connectionGeneration) return;
        if (reportedGeneration !== state.compilerGeneration) {
          throw new Error("Compiler dependencies changed. Restart the local playground.");
        }
        watchCompilerGeneration(connectionGeneration);
      } catch (error) {
        markDisconnected(error, connectionGeneration);
      }
    }, 3000);
  }

  async function connect() {
    const previousSessionId = state.sessionId;
    const connectionGeneration = ++state.connectionGeneration;
    state.connected = false;
    state.checkedAssertions = null;
    clearTimeout(state.sourceCheckTimer);
    clearTimeout(state.compilerWatchTimer);
    if (connectionGeneration > 1) {
      invalidateEditorServices();
      clearCompilation("Connection changed. Compile again for current output.");
      clearEvaluation("Connection changed. Run the expression again for a current result.");
      clearDiagnostics();
      clearAuthoring("Connection changed. Check style again for the current buffer.");
      clearInspection("Connecting to the language server\u2026");
    }
    state.sessionId = null;
    state.lspDocumentOpen = false;
    state.syncedDocumentVersion = 0;
    setConnectionStatus(accessToken ? "Connecting to the local language server\u2026" : "Starting in-browser engine\u2026");
    if (previousSessionId) closeSession(previousSessionId);
    const connectionAttempt = (async () => {
      if (accessToken) {
        const preparedGeneration = await fetchCompilerGeneration();
        if (connectionGeneration !== state.connectionGeneration) return;
        state.compilerGeneration = preparedGeneration;
        watchCompilerGeneration(connectionGeneration);
      }
      const response = await requestApi("/api/session", {});
      const sessionId = response.session;
      let sessionActivated = false;
      try {
        if (connectionGeneration !== state.connectionGeneration) return;
        await sendLspMessage(
          sessionId,
          {
            jsonrpc: "2.0",
            id: ++state.lspRequestId,
            method: "initialize",
            params: {
              processId: null,
              rootUri: null,
              capabilities: {
                general: { positionEncodings: ["utf-16"] },
                workspace: { workspaceEdit: { documentChanges: true } },
                textDocument: { codeAction: { codeActionLiteralSupport: {
                  codeActionKind: { valueSet: ["refactor.rewrite", "quickfix"] },
                } } },
              },
            },
          }
        );
        if (connectionGeneration !== state.connectionGeneration) return;
        await sendLspMessage(sessionId, { jsonrpc: "2.0", method: "initialized", params: {} });
        if (connectionGeneration !== state.connectionGeneration) return;
        state.sessionId = sessionId;
        sessionActivated = true;
        state.connected = true;
        setConnectionStatus(accessToken ? "Language server connected" : "In-browser engine ready");
        scheduleSourceCheck(0);
        if (!$("inspect-panel").hidden) refreshOutline();
      } finally {
        if (!sessionActivated) await closeSession(sessionId);
      }
    })();
    state.connectionReady = connectionAttempt;
    try {
      await connectionAttempt;
    } catch (error) {
      markDisconnected(error, connectionGeneration);
    }
  }

  async function synchronizeDocument(captured) {
    if (state.editorServices !== true || !isCurrentSnapshot(captured) || !state.connected) return false;
    if (state.syncedDocumentVersion === captured.version) return true;
    const message = state.lspDocumentOpen
      ? {
          jsonrpc: "2.0",
          method: "textDocument/didChange",
          params: {
            textDocument: { uri: DOCUMENT_URI, version: captured.version },
            contentChanges: [{ text: captured.text }],
          },
        }
      : {
          jsonrpc: "2.0",
          method: "textDocument/didOpen",
          params: {
            textDocument: {
              uri: DOCUMENT_URI,
              languageId: "holdfast",
              version: captured.version,
              text: captured.text,
            },
          },
        };
    await sendLspMessage(state.sessionId, message);
    if (captured.connectionGeneration !== state.connectionGeneration) return false;
    state.lspDocumentOpen = true;
    state.syncedDocumentVersion = captured.version;
    return isCurrentSnapshot(captured);
  }

  async function requestLanguageService(
    method,
    params = {},
    captured = captureSnapshot(),
    cancellation = null
  ) {
    if (state.editorServices !== true) return undefined;
    try {
      await state.connectionReady;
      return await enqueueLspOperation(async () => {
        if (!isCurrentSnapshot(captured) || cancellation?.isCancellationRequested || !state.connected) {
          return undefined;
        }
        if (!(await synchronizeDocument(captured))) return undefined;
        const result = await sendLspMessage(
          state.sessionId,
          {
            jsonrpc: "2.0",
            id: ++state.lspRequestId,
            method,
            params: { textDocument: { uri: DOCUMENT_URI }, ...params },
          }
        );
        return isCurrentSnapshot(captured) && !cancellation?.isCancellationRequested ? result : undefined;
      });
    } catch (error) {
      if (error.lspCode !== undefined) {
        if (isCurrentSnapshot(captured)) setActivity(`Language service refused: ${error.message}`);
      } else {
        markDisconnected(error, captured.connectionGeneration);
      }
      return undefined;
    }
  }

  async function applyAnalysisResult(result, captured, ticket) {
    if (!tickets.isCurrent("analysis", ticket, captured)) return;
    if (typeof result.editorServices !== "boolean") {
      throw new Error("The compiler returned incomplete editor-service availability.");
    }
    const editorServicesWereAvailable = state.editorServices;
    state.editorServices = state.connected ? result.editorServices : null;
    state.bindingRepair = state.editorServices === false && !result.ok && result.error?.kind === "syntax"
      ? possibleBindingRepair(captured.text) : null;
    updateEditorServiceControls();
    setConsoleFunctions(checkedConsoleFunctions(result, captured.text));
    showCompilerDiagnostics(result, captured);
    if (state.editorServices === false) {
      clearAuthoring(state.bindingRepair !== null
        ? "Choose Check style to check the source with explicit let bindings."
        : "Style checks and binding previews are available for pure Nat and bool modules.");
      clearInspection("Symbol inspection is available for pure Nat and bool modules.");
    } else if (state.editorServices === true && editorServicesWereAvailable !== true) {
      clearAuthoring("Choose Check style to see findings for the current source.");
      if ($("inspect-panel").hidden) {
        clearInspection("Open Inspect to load the current outline.");
      }
    }
    if (state.editorServices === true) {
      try {
        await enqueueLspOperation(() => synchronizeDocument(captured));
        if (tickets.isCurrent("analysis", ticket, captured) && !$("inspect-panel").hidden) {
          refreshOutline();
        }
      } catch (error) {
        if (tickets.isCurrent("analysis", ticket, captured)) {
          markDisconnected(error, captured.connectionGeneration);
        }
      }
    }
  }

  function scheduleSourceCheck(delayMs = 280) {
    clearTimeout(state.sourceCheckTimer);
    const ticket = tickets.next("analysis");
    state.sourceCheckTimer = setTimeout(async () => {
      const captured = captureSnapshot();
      try {
        await state.connectionReady;
        if (!tickets.isCurrent("analysis", ticket, captured) || !state.connected) return;
        const [result, sourceHash] = await Promise.all([
          requestApi("/api/compile", { source: captured.text }),
          sha256Hex(captured.text),
        ]);
        if (!tickets.isCurrent("analysis", ticket, captured)) return;
        if (result.sourceHash !== sourceHash) {
          throw new Error("The compiler response does not match the requested source.");
        }
        await applyAnalysisResult(result, captured, ticket);
      } catch (error) {
        if (!tickets.isCurrent("analysis", ticket, captured)) return;
        invalidateEditorServices();
        const message = `Source check unavailable. ${error.message}`;
        clearDiagnostics(message, "Unavailable");
        clearAuthoring(message);
        clearInspection(message);
        setActivity("Source check unavailable. Select Compile to retry.");
      }
    }, delayMs);
  }

  function clearEvaluation(message = "Select Run to try your expression. Suggestions run as soon as you select them.") {
    tickets.invalidate("evaluate");
    syncDraft();
    $("intro-run").disabled = $("evaluate-button").disabled = false;
    const emptyBox = element("div", "empty-console");
    emptyBox.append(
      element("p", "muted-message", message)
    );
    $("console-result").replaceChildren(emptyBox);
  }

  function warnBeforeLeaving(event) {
    event.preventDefault();
    event.returnValue = true;
  }

  function draftKey() {
    return `holdfast-draft-v1:${location.pathname}:${state.exampleName}`;
  }

  function fitsDraft(draft) {
    return typeof draft?.text === "string" && typeof draft.expression === "string" &&
      (draft.valueType === "Nat" || draft.valueType === "bool") &&
      utf8Bytes(draft.text).length <= MAX_SOURCE_BYTES &&
      utf8Bytes(draft.expression).length <= MAX_CONSOLE_EXPRESSION_BYTES;
  }

  function offerDraft() {
    $("keep-draft").checked = false;
    state.pendingDraft = null;
    $("draft-status").textContent = "";
    try {
      const draft = JSON.parse(sessionStorage.getItem(draftKey()));
      if (fitsDraft(draft)) state.pendingDraft = draft;
    } catch {
      // Tab storage may be disabled or contain an unreadable entry.
    }
    syncDraft();
  }

  function removeDraft() {
    try {
      sessionStorage.removeItem(draftKey());
      $("draft-status").textContent = "";
      return true;
    } catch {
      $("draft-status").textContent = "Could not remove the draft from this tab.";
      return false;
    }
  }

  function syncDraft() {
    const edited = state.text !== EXAMPLES[state.exampleName].source;
    const pending = state.pendingDraft !== null;
    const keep = $("keep-draft");
    const status = $("draft-status");
    $("draft-bar").hidden = !edited && !pending;
    $("draft-choice").hidden = pending;
    $("restore-draft").hidden = !pending;
    $("discard-draft").hidden = !pending;
    if (edited && state.text !== state.downloaded) window.addEventListener("beforeunload", warnBeforeLeaving);
    else window.removeEventListener("beforeunload", warnBeforeLeaving);
    if (pending) {
      status.textContent = "This example has a draft in this tab.";
      return;
    }
    if (!keep.checked) return;
    if (!edited) {
      removeDraft();
      keep.checked = false;
      return;
    }
    const draft = { text: state.text, expression: $("expression").value, valueType: $("value-type").value };
    if (!fitsDraft(draft)) {
      status.textContent = "Draft too large. Use Save to download your source.";
      return;
    }
    try {
      sessionStorage.setItem(draftKey(), JSON.stringify(draft));
      status.textContent = "Draft saved until this tab closes.";
    } catch {
      status.textContent = "Draft unavailable. Use Save to download your source.";
    }
  }

  function sourceChanged(text) {
    if (text === state.text) return;
    state.text = text;
    $("edited-source").hidden = text === EXAMPLES[state.exampleName].source;
    state.version++;
    invalidateEditorServices();
    clearCompilation("Source changed. Compile again to check this version.");
    clearEvaluation();
    if (state.lastBufferEdit && state.lastBufferEdit.after !== text) {
      state.lastBufferEdit = null;
      $("undo-buffer").disabled = true;
    }
    if (state.connected) clearDiagnostics();
    setActivity("Source changed");
    scheduleSourceCheck();
  }

  function setSource(text) {
    $("source-fallback").value = text;
    if (state.model) state.model.setValue(text);
    else sourceChanged(text);
  }

  function monacoPositionToLsp(position) {
    return { line: position.lineNumber - 1, character: position.column - 1 };
  }
  function lspRangeToMonaco(range) {
    return {
      startLineNumber: range.start.line + 1,
      startColumn: range.start.character + 1,
      endLineNumber: range.end.line + 1,
      endColumn: range.end.character + 1,
    };
  }
  function monacoRangeToLsp(range) {
    return {
      start: { line: range.startLineNumber - 1, character: range.startColumn - 1 },
      end: { line: range.endLineNumber - 1, character: range.endColumn - 1 },
    };
  }

  function lspPositionToOffset(text, position) {
    const lines = text.split(/\r\n|\n|\r/);
    const separators = text.match(/\r\n|\n|\r/g) || [];
    let offset = 0;
    for (let line = 0; line < position.line; line++) {
      offset += lines[line].length + separators[line].length;
    }
    return offset + position.character;
  }

  function offsetToLspPosition(text, offset) {
    const lines = text.slice(0, offset).split(/\r\n|\n|\r/);
    return { line: lines.length - 1, character: lines.at(-1).length };
  }

  function compilerPositionToLsp(line, column) {
    const sourceLine = state.text.split(/\r\n|\n|\r/)[line - 1] || "";
    return {
      line: line - 1,
      character: Array.from(sourceLine)
        .slice(0, column - 1)
        .join("").length,
    };
  }

  function revealSource(range) {
    expandSource(true);
    $("editor-shell").scrollIntoView({ block: "nearest", behavior: "instant" });
    if (state.editor) {
      state.editor.setSelection(lspRangeToMonaco(range));
      state.editor.revealRangeInCenter(lspRangeToMonaco(range));
      state.editor.focus();
    } else {
      const textarea = $("source-fallback");
      textarea.focus();
      textarea.setSelectionRange(
        lspPositionToOffset(textarea.value, range.start),
        lspPositionToOffset(textarea.value, range.end)
      );
      const lineHeight = Number.parseFloat(getComputedStyle(textarea).lineHeight) || 22;
      textarea.scrollTop = Math.max(
        0,
        range.start.line * lineHeight - textarea.clientHeight / 2
      );
    }
  }

  function replaceBuffer(text, editSource) {
    if (text === state.text) return;
    const before = state.text;
    if (state.editor) {
      state.editor.pushUndoStop();
      state.editor.executeEdits(editSource, [{ range: state.model.getFullModelRange(), text }]);
      state.editor.pushUndoStop();
    } else {
      setSource(text);
    }
    state.lastBufferEdit = { before, after: state.text, inEditor: Boolean(state.editor) };
    $("undo-buffer").disabled = false;
  }

  function clearAuthoring(message) {
    tickets.invalidate("authoring");
    state.bindingPreview = null;
    $("check-authoring").disabled = !canCheckStyle();
    $("apply-binding-preview").disabled = true;
    $("authoring-summary").textContent = message;
    $("authoring-findings").replaceChildren();
    $("binding-preview").textContent = "No current preview.";
  }

  async function checkAuthoring() {
    if (!canCheckStyle()) return;
    const captured = captureSnapshot();
    const ticket = tickets.next("authoring");
    const stillCurrent = () => tickets.isCurrent("authoring", ticket, captured);
    state.bindingPreview = null;
    $("check-authoring").disabled = true;
    $("apply-binding-preview").disabled = true;
    $("authoring-summary").textContent = "Checking the complete source with the compiler\u2026";
    $("authoring-findings").replaceChildren();
    $("binding-preview").textContent = "Waiting for a checked candidate\u2026";
    try {
      const [result, sourceHash] = await Promise.all([
        requestApi("/api/authoring", { source: captured.text }),
        sha256Hex(captured.text),
      ]);
      if (!stillCurrent()) return;
      if (result.sourceHash !== sourceHash) {
        throw new Error("The authoring response does not match the requested source.");
      }
      if (!result.ok) throw new Error(errorText(result.error));
      if (!Array.isArray(result.findings) || typeof result.bindingPreview !== "string") {
        throw new Error("The authoring service returned an incomplete result.");
      }
      if (result.bindingPreview !== (state.bindingRepair ?? captured.text)) {
        throw new Error("The preview contains changes beyond the expected let insertions.");
      }
      const changed = result.bindingPreview !== captured.text;
      state.bindingPreview = { captured, candidate: result.bindingPreview };
      $("authoring-summary").textContent =
        `${result.findings.length} advisory finding${result.findings.length === 1 ? "" : "s"} \u00b7 source SHA-256 ${sourceHash.slice(0, 12)} \u00b7 ${changed ? "binding preview available" : "no binding edits needed"}`;
      $("authoring-findings").replaceChildren(
        ...result.findings.map((finding) => {
          const item = element("button", "diagnostic-item advisory-item");
          item.type = "button";
          item.append(
            element("span", "diagnostic-site", `${finding.code} \u00b7 ${finding.line}:${finding.column}`),
            element("span", "diagnostic-message", finding.message)
          );
          item.addEventListener("click", () => {
            if (!isCurrentSnapshot(captured)) return;
            const position = compilerPositionToLsp(finding.line, finding.column);
            revealSource({ start: position, end: position });
          });
          return item;
        })
      );
      $("binding-preview").textContent = result.bindingPreview;
      $("apply-binding-preview").disabled = !changed;
      setActivity(
        changed
          ? "Authoring check ready; review the binding preview"
          : "Authoring check ready; no binding edits needed"
      );
    } catch (error) {
      if (!stillCurrent()) return;
      state.bindingPreview = null;
      $("authoring-summary").textContent = `Authoring check unavailable: ${error.message}`;
      $("binding-preview").textContent = "No checked preview available.";
      setActivity("Authoring check unavailable");
    } finally {
      if (stillCurrent()) $("check-authoring").disabled = !canCheckStyle();
    }
  }

  function clearInspection(message) {
    tickets.invalidate("outline", "inspect");
    state.outlineSnapshot = null;
    state.inspectionPending = false;
    $("refresh-outline").disabled = state.editorServices !== true;
    $("inspect-symbol").disabled = state.editorServices !== true;
    $("outline").replaceChildren(element("p", "muted-message", message));
    $("symbol-details").textContent =
      "Select a symbol from the current outline or inspect an identifier at the source cursor.";
    $("symbol-references").replaceChildren();
  }

  async function refreshOutline() {
    if (state.editorServices !== true) return;
    const captured = captureSnapshot();
    clearInspection("Loading compiler-resolved symbols\u2026");
    const ticket = tickets.next("outline");
    const stillCurrent = () => tickets.isCurrent("outline", ticket, captured);
    $("refresh-outline").disabled = true;
    $("outline").replaceChildren(
      element("p", "muted-message", "Loading compiler-resolved symbols\u2026")
    );
    try {
      const result = await requestLanguageService("textDocument/documentSymbol", {}, captured);
      if (!stillCurrent()) return;
      if (!result) {
        clearInspection("Outline unavailable. Check the connection and source, then refresh.");
        return;
      }
      state.outlineSnapshot = captured;
      const symbols = result.filter((symbol) => symbol.location?.uri === DOCUMENT_URI);
      $("outline").replaceChildren(
        ...(symbols.length
          ? symbols.map((symbol) => {
              const item = element("button", "symbol-item");
              item.type = "button";
              item.append(
                element("span", "symbol-name", symbol.name),
                element(
                  "span",
                  "symbol-site",
                  `${symbol.kind === 12 ? "function" : symbol.kind === 14 ? "constant" : "binding"} \u00b7 ${symbol.location.range.start.line + 1}:${symbol.location.range.start.character + 1}`
                )
              );
              item.addEventListener("click", () => {
                if (!isCurrentSnapshot(captured)) return;
                revealSource(symbol.location.range);
                inspectSymbol(symbol.location.range.start);
              });
              return item;
            })
          : [element("p", "muted-message", "No resolved symbols returned for this source.")])
      );
    } finally {
      if (stillCurrent()) $("refresh-outline").disabled = false;
    }
  }

  async function inspectSymbol(position = null) {
    if (state.editorServices !== true) return;
    const captured = captureSnapshot();
    const ticket = tickets.next("inspect");
    const stillCurrent = () => tickets.isCurrent("inspect", ticket, captured);
    if (!position) {
      position = state.editor
        ? monacoPositionToLsp(state.editor.getPosition())
        : offsetToLspPosition(state.text, $("source-fallback").selectionStart);
    }
    $("inspect-symbol").disabled = true;
    state.inspectionPending = true;
    state.inspectionSelectionKey = sourceSelectionKey();
    $("symbol-details").textContent = "Inspecting the selected identifier\u2026";
    $("symbol-references").replaceChildren();
    try {
      const [hover, references] = await Promise.all([
        requestLanguageService("textDocument/hover", { position }, captured),
        requestLanguageService(
          "textDocument/references",
          { position, context: { includeDeclaration: true } },
          captured
        ),
      ]);
      if (!stillCurrent()) return;
      if (hover === undefined || references === undefined) {
        clearInspection(
          "Inspection unavailable. Refresh the outline when language services are ready."
        );
        $("symbol-details").textContent =
          "Inspection unavailable. Check the connection and source, then retry.";
        return;
      }
      $("symbol-details").textContent =
        typeof hover?.contents === "string"
          ? hover.contents
          : hover?.contents?.value || "No resolved identifier at this source position.";
      const local = (references || []).filter((reference) => reference.uri === DOCUMENT_URI);
      $("symbol-references").append(
        element(
          "p",
          "muted-message",
          `${local.length} resolved occurrence${local.length === 1 ? "" : "s"}, including the declaration.`
        )
      );
      const lines = captured.text.split(/\r\n|\n|\r/);
      for (const reference of local) {
        const item = element("button", "reference-item");
        item.type = "button";
        item.append(
          element(
            "span",
            "symbol-site",
            `${reference.range.start.line + 1}:${reference.range.start.character + 1}`
          ),
          element("span", "reference-source", lines[reference.range.start.line].trim())
        );
        item.addEventListener("click", () => {
          if (isCurrentSnapshot(captured)) revealSource(reference.range);
        });
        $("symbol-references").append(item);
      }
    } finally {
      if (stillCurrent()) {
        state.inspectionPending = false;
        $("inspect-symbol").disabled = false;
      }
    }
  }

  function sourceSelectionKey() {
    if (state.editor) return JSON.stringify(state.editor.getSelection());
    const source = $("source-fallback");
    return `${source.selectionStart}:${source.selectionEnd}`;
  }

  function sourceSelectionChanged() {
    if (state.editorServices !== true) return;
    if (!state.inspectionPending || state.inspectionSelectionKey === sourceSelectionKey()) return;
    tickets.invalidate("inspect");
    state.inspectionPending = false;
    $("inspect-symbol").disabled = false;
    $("symbol-details").textContent =
      "Source selection changed. Inspect the current identifier again.";
    $("symbol-references").replaceChildren();
  }

  function download(text, name) {
    const url = URL.createObjectURL(new Blob([text], { type: "text/plain;charset=utf-8" }));
    const anchor = element("a");
    anchor.href = url;
    anchor.download = name;
    document.body.append(anchor);
    anchor.click();
    anchor.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
  }

  function checkedConsoleFunctions(result, text) {
    if (!result.ok) return;
    if (!accessToken) return result.consoleFunctions;
    if (!result.editorServices) return;
    // The native compiler accepted a pure module. Read signatures without evaluating it again.
    try {
      return parsePureModule(text).parsed.declarations.filter(decl => decl.kind === "function").map(decl => ({
        name: decl.name.text,
        result: decl.result,
        parameterNames: decl.parameters.map(([name]) => name.text),
        parameterTypes: decl.parameters.map(([, type]) => type),
      }));
    } catch {
      // Keep the native verdict if the browser cannot supply argument controls.
      return;
    }
  }

  function replacementCall(example, suggestions) {
    const expression = $("expression").value;
    if (state.automaticExpression !== expression) return;
    if (state.text === example.source) return example;
    const current = directConsoleCall(state.consoleFunctions, expression);
    if (current?.literal) return;
    // Some catalog exercises take records or vectors and have no scalar argument controls.
    if (!accessToken && expression === example.expression && !current &&
        parseMathSyntax(state.text).module.declarations.some(decl =>
          decl.body && !state.consoleFunctions.has(decl.name) && expression.startsWith(`${decl.name}(`))) return;
    return suggestions[0] ?? { expression: "", valueType: "Nat" };
  }

  function setConsoleFunctions(checkedFunctions) {
    const functions = checkedFunctions ?? [];
    state.consoleFunctions = new Map(functions.map(fn => [fn.name, fn]));
    const prompt = element("option", "", "Choose…");
    prompt.value = "";
    prompt.disabled = true;
    $("console-function").replaceChildren(prompt, ...functions.map(fn => {
      const option = element("option", "", fn.name);
      option.value = fn.name;
      return option;
    }));
    $("console-controls").hidden = !functions.length;
    const example = EXAMPLES[state.exampleName];
    const original = state.text === example.source;
    const suggestions = original ? example.suggestions
      : functions.filter(fn => !fn.hasPreconditions).slice(0, 4).map(fn => consoleCall(fn));
    renderSuggestions(suggestions);
    $("example-summary").textContent = original ? example.summary : functions.length
      ? "Choose a function in the Console or enter an expression to run."
      : "Enter a Nat or bool expression in the Console to run it.";
    const next = checkedFunctions && replacementCall(example, suggestions);
    if (next && next.expression !== $("expression").value) {
      setConsoleExpression(next, { automatic: true });
      clearEvaluation(next.expression ? "Select Run to try this call." : "Enter an expression to evaluate.");
    } else {
      renderConsoleArguments();
    }
  }

  function setConsoleExpression({ expression, valueType }, { automatic = false, override = false } = {}) {
    state.automaticExpression = automatic ? expression : null;
    state.resultTypeOverride = override;
    $("expression").value = expression;
    $("value-type").value = valueType;
    renderConsoleArguments();
  }

  function consoleCall(fn, previous) {
    const values = fn.parameterNames.map((name, i) => {
      const index = previous?.literal ? previous.signature.parameterNames.indexOf(name) : -1;
      if (index >= 0 && previous.signature.parameterTypes[index] === fn.parameterTypes[i]) {
        return previous.call.children[index].value;
      }
      return fn.parameterTypes[i] === "bool" ? false : 0;
    });
    return { expression: `${fn.name}(${values.join(", ")})`, valueType: fn.result };
  }

  function selectConsoleFunction() {
    const fn = state.consoleFunctions.get($("console-function").value);
    if (!fn) return;
    const previous = directConsoleCall(state.consoleFunctions, $("expression").value);
    setConsoleExpression(consoleCall(fn, previous));
    clearEvaluation();
  }

  function argumentField(name, arg, range, onChange) {
    const field = element("div", "console-argument");
    const label = element("label", "argument-label");
    const input = element("input");
    input.dataset.parameter = name;
    label.append(element("span", "", name), input);
    field.append(label);
    if (arg.kind === "bool") {
      input.type = "checkbox";
      input.checked = arg.value;
      input.addEventListener("input", () => onChange(String(input.checked)));
      return field;
    }

    input.type = "text";
    input.inputMode = "numeric";
    input.pattern = `[0-9]{1,${MAX_LITERAL_DIGITS}}`;
    input.required = true;
    input.value = arg.value.replaceAll("_", "");
    let slider;
    function syncSlider() {
      if (!slider) return;
      const value = BigInt(input.value);
      slider.hidden = value < range[0] || value > range[1];
      if (!slider.hidden) slider.value = input.value;
    }
    if (Array.isArray(range)) {
      slider = element("input");
      slider.type = "range";
      slider.setAttribute("aria-label", `Adjust ${name}`);
      slider.min = String(range[0]);
      slider.max = String(range[1]);
      syncSlider();
      slider.addEventListener("input", () => {
        input.value = slider.value;
        onChange(input.value);
      });
      field.append(slider);
    }
    input.addEventListener("input", () => {
      const valid = input.value.length <= MAX_LITERAL_DIGITS && /^[0-9]+$/.test(input.value);
      if (valid) syncSlider();
      onChange(valid ? input.value : null);
    });
    return field;
  }

  function renderConsoleArguments() {
    const container = $("console-arguments");
    const expression = $("expression").value;
    const current = directConsoleCall(state.consoleFunctions, expression);
    container.replaceChildren();
    $("console-function").value = current?.literal ? current.signature.name : "";
    if (current && !state.resultTypeOverride && $("value-type").value !== current.signature.result) {
      $("value-type").value = current.signature.result;
      clearEvaluation("Result type updated. Select Run to try the expression.");
    }
    if (!current?.literal) return;
    const { call, signature } = current;
    const example = EXAMPLES[state.exampleName];
    const ranges = state.text === example.source ? example.ranges?.[signature.name] : null;
    const values = call.children.map(arg => String(arg.value));
    call.children.forEach((arg, i) => {
      const name = signature.parameterNames[i];
      const field = argumentField(name, arg, ranges?.[name], value => {
        if (!container.contains(field)) return;
        state.automaticExpression = null;
        state.resultTypeOverride = false;
        values[i] = value;
        if (values.includes(null)) {
          $("expression").value = "";
          clearEvaluation(`Enter a natural number of up to ${MAX_LITERAL_DIGITS} digits in each number field.`);
          return;
        }
        // Replace only the literal tokens in the single-line input, preserving labels and spacing.
        let cursor = 0;
        let edited = "";
        call.children.forEach((child, index) => {
          const start = child.site.column - 1;
          edited += expression.slice(cursor, start) + values[index];
          cursor = start + String(child.value).length;
        });
        $("expression").value = edited + expression.slice(cursor);
        $("value-type").value = signature.result;
        clearEvaluation("Arguments changed. Select Run to update the result.");
      });
      container.append(field);
    });
  }

  function renderSuggestions(suggestions) {
    const container = $("expression-suggestions");
    if (!container) return;
    container.replaceChildren();
    if (!Array.isArray(suggestions) || !suggestions.length) return;
    container.append(element("span", "suggestion-label", "Try:"));
    for (const item of suggestions) {
      const chip = element("button", "suggestion-chip", `${item.expression} : ${item.valueType}`);
      chip.type = "button";
      chip.addEventListener("click", () => {
        if (!container.contains(chip)) return;
        setConsoleExpression(item);
        void evaluate();
      });
      container.append(chip);
    }
  }

  function updateActiveExampleUi(name) {
    const example = EXAMPLES[name];
    if ($("example-summary")) {
      $("example-summary").textContent = example?.summary || "";
    }
    document.querySelectorAll("[data-load-example]").forEach((button) => {
      if (!button.classList?.contains("quick-chip")) return;
      const active = button.getAttribute("data-load-example") === name;
      button.classList.toggle("is-active", active);
      button.setAttribute("aria-pressed", String(active));
    });
  }

  function expandSource(expanded) {
    const toggle = $("toggle-source");
    toggle.setAttribute("aria-expanded", String(expanded));
    toggle.textContent = expanded ? "Hide source" : "Show source";
    if (expanded) state.editor?.layout?.();
  }

  function loadExample(name, { scrollIntoView = false } = {}) {
    const example = EXAMPLES[name];
    if (!example) return;
    if (
      state.text !== EXAMPLES[state.exampleName].source && state.text !== state.downloaded &&
      state.text !== example.source &&
      !window.confirm("Replace your source edits? Use Save first to keep a file.")
    ) {
      $("examples").value = state.exampleName;
      return;
    }
    if (state.text !== example.source) state.checkedAssertions = null;
    $("keep-draft").checked = false;
    state.downloaded = null;
    state.exampleName = name;
    $("examples").value = name;
    setConsoleExpression(example, { automatic: true });
    updateActiveExampleUi(name);
    renderSuggestions(example.suggestions);
    clearEvaluation();
    if (state.text !== example.source) setSource(example.source);
    $("edited-source").hidden = true;
    offerDraft();
    expandSource(true);
    const query = new URLSearchParams(location.search);
    query.set("example", name);
    history.replaceState(null, "", `${location.pathname}?${query}#playground`);
    selectTab("console");
    state.editor?.setPosition({ lineNumber: 1, column: 1 });
    setActivity("Example loaded");
    if (scrollIntoView) {
      $("examples").focus({ preventScroll: true });
      $("playground").scrollIntoView({ block: "start" });
    }
  }

  function plaintextMarkdown(text) {
    const runs = String(text).match(/`+/g) || [];
    const fence = "`".repeat(Math.max(3, ...runs.map((run) => run.length + 1)));
    return { value: `${fence}text\n${text}\n${fence}`, isTrusted: false, supportHtml: false };
  }

  function lspLocationsToMonaco(result) {
    return (Array.isArray(result) ? result : result ? [result] : [])
      .filter((location) => location.uri === DOCUMENT_URI)
      .map((location) => ({
        uri: monaco.Uri.parse(location.uri),
        range: lspRangeToMonaco(location.range),
      }));
  }

  function registerLanguage() {
    monaco.languages.register({ id: "holdfast", extensions: [".hf"] });
    monaco.languages.setLanguageConfiguration("holdfast", {
      comments: {
        lineComment: "//",
        blockComment: ["/*", "*/"],
      },
      brackets: [
        ["{", "}"],
        ["[", "]"],
        ["(", ")"],
      ],
      autoClosingPairs: [
        { open: "{", close: "}" },
        { open: "[", close: "]" },
        { open: "(", close: ")" },
        { open: '"', close: '"', notIn: ["string", "comment"] },
      ],
      surroundingPairs: [
        { open: "{", close: "}" },
        { open: "[", close: "]" },
        { open: "(", close: ")" },
        { open: "<", close: ">" },
        { open: '"', close: '"' },
      ],
    });
    monaco.languages.setMonarchTokensProvider("holdfast", buildHoldFastMonarchLanguage());
    monaco.editor.defineTheme("holdfast-night", {
      base: "vs-dark",
      inherit: true,
      rules: [
        { token: "keyword", foreground: "C6AEED" },
        { token: "type", foreground: "93C6DA" },
        { token: "typeParameter", foreground: "E5C07B", fontStyle: "italic" },
        { token: "identifier", foreground: "CDD7EB" },
        { token: "comment", foreground: "687D85", fontStyle: "italic" },
        { token: "string", foreground: "A8D4A2" },
        { token: "number", foreground: "D9BA8B" },
        { token: "constant", foreground: "D9BA8B" },
        { token: "operator", foreground: "AAB6D2" },
        { token: "delimiter.angle", foreground: "89B4FA" },
        { token: "function", foreground: "BDCDFF" },
        { token: "parameter", foreground: "B5D4DB" },
        { token: "variable", foreground: "C8D4E9" },
      ],
      colors: {
        "editor.background": "#0E131D",
        "editor.foreground": "#D3DFF2",
        "editorLineNumber.foreground": "#4B5973",
        "editorLineNumber.activeForeground": "#A3B4D4",
        "editor.selectionBackground": "#32487880",
        "editor.inactiveSelectionBackground": "#303C5655",
        "editor.lineHighlightBackground": "#17203370",
        "editorCursor.foreground": "#8FAEFF",
        "editorIndentGuide.background1": "#27314470",
        "editorIndentGuide.activeBackground1": "#53607A",
        "editorWidget.background": "#172030",
        "editorWidget.border": "#364561",
        "editorHoverWidget.background": "#172030",
        "editorHoverWidget.border": "#364561",
        "editorInlayHint.background": "#1C263555",
        "editorInlayHint.foreground": "#7E94B8",
        "editorError.foreground": "#F48FA1",
      },
    });
    monaco.languages.registerHoverProvider("holdfast", {
      async provideHover(model, position, cancellation) {
        const result = await requestLanguageService(
          "textDocument/hover",
          { position: monacoPositionToLsp(position) },
          captureSnapshot(),
          cancellation
        );
        if (!result) return null;
        const content =
          typeof result.contents === "string"
            ? result.contents
            : result.contents?.value || "";
        return {
          contents: [plaintextMarkdown(content)],
          ...(result.range ? { range: lspRangeToMonaco(result.range) } : {}),
        };
      },
    });
    monaco.languages.registerDefinitionProvider("holdfast", {
      async provideDefinition(model, position, cancellation) {
        return lspLocationsToMonaco(
          await requestLanguageService(
            "textDocument/definition",
            { position: monacoPositionToLsp(position) },
            captureSnapshot(),
            cancellation
          )
        );
      },
    });
    monaco.languages.registerReferenceProvider("holdfast", {
      async provideReferences(model, position, context, cancellation) {
        return lspLocationsToMonaco(
          await requestLanguageService(
            "textDocument/references",
            {
              position: monacoPositionToLsp(position),
              context: { includeDeclaration: context.includeDeclaration },
            },
            captureSnapshot(),
            cancellation
          )
        );
      },
    });
    monaco.languages.registerDocumentSymbolProvider("holdfast", {
      async provideDocumentSymbols(model, cancellation) {
        const result = await requestLanguageService(
          "textDocument/documentSymbol",
          {},
          captureSnapshot(),
          cancellation
        );
        return (result || []).map((symbol) => ({
          name: symbol.name,
          detail: "",
          kind: symbol.kind - 1,
          tags: [],
          range: lspRangeToMonaco(symbol.location.range),
          selectionRange: lspRangeToMonaco(symbol.location.range),
          children: [],
        }));
      },
    });
    monaco.languages.registerInlayHintsProvider("holdfast", {
      async provideInlayHints(model, range, cancellation) {
        const result = await requestLanguageService(
          "textDocument/inlayHint",
          { range: monacoRangeToLsp(range) },
          captureSnapshot(),
          cancellation
        );
        return {
          hints: (result || []).map((hint) => ({
            position: {
              lineNumber: hint.position.line + 1,
              column: hint.position.character + 1,
            },
            label: hint.label,
            kind: hint.kind === 2 ? monaco.languages.InlayHintKind.Parameter : monaco.languages.InlayHintKind.Type,
            paddingLeft: Boolean(hint.paddingLeft),
            paddingRight: Boolean(hint.paddingRight),
          })),
          dispose() {},
        };
      },
    });
    monaco.languages.registerCodeActionProvider("holdfast", {
      providedCodeActionKinds: ["refactor.rewrite", "quickfix"],
      async provideCodeActions(model, range, context, cancellation) {
        const captured = captureSnapshot();
        const versionId = model.getVersionId();
        const result = await requestLanguageService("textDocument/codeAction", {
          textDocument: { uri: DOCUMENT_URI, version: captured.version },
          range: monacoRangeToLsp(range),
          context: { diagnostics: [], ...(context.only ? { only: [context.only] } : {}) },
        }, captured, cancellation);
        const actions = [];
        if (model === state.model && model.getVersionId() === versionId && isCurrentSnapshot(captured)) {
          for (const item of result || []) {
            const changes = item.edit?.documentChanges;
            if (changes?.length !== 1 || changes[0].textDocument.uri !== DOCUMENT_URI ||
                changes[0].textDocument.version !== captured.version) continue;
            actions.push({ title: item.title, kind: item.kind,
              edit: { edits: changes[0].edits.map(edit => ({
                resource: model.uri, versionId,
                textEdit: { range: lspRangeToMonaco(edit.range), text: edit.newText },
              })) } });
          }
        }
        return { actions, dispose() {} };
      },
    });
    monaco.languages.registerDocumentSemanticTokensProvider("holdfast", {
      getLegend() {
        return {
          tokenTypes: [...HOLDFAST_GRAMMAR.semanticTokenTypes],
          tokenModifiers: [...HOLDFAST_GRAMMAR.semanticTokenModifiers],
        };
      },
      async provideDocumentSemanticTokens(model, lastResultId, cancellation) {
        if (state.connected && state.editorServices === true) {
          const result = await requestLanguageService(
            "textDocument/semanticTokens/full",
            {},
            captureSnapshot(),
            cancellation
          );
          if (result && Array.isArray(result.data) && result.data.length > 0) {
            return { data: new Uint32Array(result.data) };
          }
        }
        const projected = projectGrammarSemanticTokens(model.getValue());
        return projected ? { data: new Uint32Array(projected.data) } : null;
      },
      releaseDocumentSemanticTokens() {},
    });
    monaco.languages.registerDocumentFormattingEditProvider("holdfast", {
      async provideDocumentFormattingEdits(model, options, cancellation) {
        const result = await requestLanguageService(
          "textDocument/formatting",
          { options: { tabSize: options.tabSize, insertSpaces: options.insertSpaces } },
          captureSnapshot(),
          cancellation
        );
        return (result || []).map((edit) => ({
          range: lspRangeToMonaco(edit.range),
          text: edit.newText,
        }));
      },
    });
  }

  const fallback = $("source-fallback");
  let composing = false;
  fallback.addEventListener("compositionstart", () => { composing = true; });
  fallback.addEventListener("compositionend", () => { composing = false; });

  async function loadEditor() {
    $("editor-notice").hidden = false;
    try {
      monaco = await loadMonaco();
      if (composing) {
        await new Promise(resolve => {
          fallback.addEventListener("compositionend", () => setTimeout(resolve, 0), { once: true });
        });
      }
      registerLanguage();
      const focused = document.activeElement === fallback;
      state.model = monaco.editor.createModel(
        state.text,
        "holdfast",
        monaco.Uri.parse(DOCUMENT_URI)
      );
      $("editor").hidden = false;
      state.editor = monaco.editor.create($("editor"), {
        model: state.model,
        theme: "holdfast-night",
        automaticLayout: true,
        fontFamily: '"Cascadia Code", "SFMono-Regular", Consolas, "Liberation Mono", monospace',
        fontSize: 13,
        lineHeight: 23,
        padding: { top: 20, bottom: 20 },
        minimap: { enabled: false },
        scrollBeyondLastLine: false,
        smoothScrolling: true,
        renderLineHighlight: "line",
        lineNumbersMinChars: 3,
        glyphMargin: false,
        folding: false,
        fontLigatures: false,
        tabSize: 4,
        insertSpaces: true,
        wordWrap: "off",
        inlayHints: {
          enabled: state.editorServices === true && $("show-hints").checked ? "on" : "off",
        },
        "semanticHighlighting.enabled": $("show-semantics").checked,
        quickSuggestions: false,
        suggestOnTriggerCharacters: false,
        wordBasedSuggestions: "off",
        ariaLabel: "HoldFast source editor",
        contextmenu: true,
      });
      state.model.onDidChangeContent(() => {
        $("source-fallback").value = state.model.getValue();
        sourceChanged(state.model.getValue());
      });
      state.editor.onDidChangeCursorPosition(({ position }) => {
        $("cursor-position").textContent = `Ln ${position.lineNumber}, Col ${position.column}`;
        sourceSelectionChanged();
      });
      state.editor.onDidChangeCursorSelection(sourceSelectionChanged);
      state.editor.addCommand(
        monaco.KeyMod.CtrlCmd | monaco.KeyCode.Enter,
        compile
      );
      if (focused || fallback.selectionStart !== fallback.selectionEnd) {
        const start = state.model.getPositionAt(fallback.selectionStart);
        const end = state.model.getPositionAt(fallback.selectionEnd);
        const [anchor, cursor] = fallback.selectionDirection === "backward" ? [end, start] : [start, end];
        state.editor.setSelection(monaco.Selection.fromPositions(anchor, cursor));
        state.editor.setScrollTop(fallback.scrollTop);
        state.editor.setScrollLeft(fallback.scrollLeft);
      }
      fallback.hidden = true;
      if (focused) state.editor.focus();
      $("editor-notice").hidden = true;
      updateEditorServiceControls();
      scheduleSourceCheck(0);
    } catch {
      state.editor?.dispose();
      state.model?.dispose();
      state.editor = null;
      state.model = null;
      monaco = null;
      $("show-hints").disabled = true;
      $("show-semantics").disabled = true;
      $("editor").hidden = true;
      fallback.hidden = false;
      $("editor-notice").textContent =
        "Plain-text mode: the code editor could not load. You can still edit source and use the compiler.";
      $("editor-notice").hidden = false;
      updateEditorServiceControls();
    }
  }

  function selectTab(name) {
    document.querySelectorAll("[data-tab]").forEach((button) => {
      const selected = button.dataset.tab === name;
      button.classList.toggle("active", selected);
      button.setAttribute("aria-selected", String(selected));
      button.tabIndex = selected ? 0 : -1;
      $(`${button.dataset.tab}-panel`).hidden = !selected;
    });
    if (name === "inspect" && !state.outlineSnapshot) refreshOutline();
  }

  function errorText(error) {
    if (!error || typeof error === "string") {
      return error || "The compiler refused this input.";
    }
    return `${error.kind || "error"} at ${error.line || 1}:${error.column || 1}: ${error.message || "The compiler refused this input."}`;
  }

  async function compile() {
    const captured = captureSnapshot();
    const ticket = tickets.next("compile");
    clearTimeout(state.sourceCheckTimer);
    const analysisTicket = tickets.next("analysis");
    const stillCurrent = () => tickets.isCurrent("compile", ticket, captured);
    selectTab("gallina");
    state.gallina = "";
    $("copy-output").disabled = true;
    $("download-output").disabled = true;
    $("compile-button").disabled = true;
    $("compile-summary").textContent = "Compiling the current source\u2026";
    $("gallina-output").textContent = "";
    setActivity("Compiling\u2026");
    try {
      const [result, sourceHash] = await Promise.all([
        requestApi("/api/compile", { source: captured.text }),
        sha256Hex(captured.text),
      ]);
      if (!stillCurrent()) return;
      if (result.sourceHash !== sourceHash) {
        throw new Error("The compiler response does not match the requested source.");
      }
      await applyAnalysisResult(result, captured, analysisTicket);
      if (!stillCurrent()) return;
      if (!result.ok) {
        $("compile-summary").textContent = "Check Problems for the errors that prevented compilation.";
        if (!$("gallina-panel").hidden) {
          const moveFocus = document.activeElement?.closest?.("#gallina-panel, #gallina-tab");
          selectTab("problems");
          if (moveFocus) $("problems-tab").focus();
        }
        return;
      }
      if (result.sourceStatus === "evaluation-preview") {
        const guidance = "Browser preview only. Use the local compiler to generate Gallina.";
        $("compile-summary").textContent = result.uncheckedClaims.length
          ? `${guidance} See Problems for unchecked proof obligations.`
          : guidance;
        setActivity("Browser evaluation preview ready");
        return;
      }
      state.gallina = result.gallina;
      $("gallina-output").textContent = result.gallina;
      $("compile-summary").textContent =
        `${result.module} · Ready for Rocq replay`;
      $("copy-output").disabled = false;
      $("download-output").disabled = false;
      setActivity("Gallina output ready");
    } catch (error) {
      if (!stillCurrent()) return;
      if (tickets.isCurrent("analysis", analysisTicket)) invalidateEditorServices();
      $("compile-summary").textContent = "Compilation unavailable";
      $("gallina-output").textContent = error.message;
      setActivity("Compilation unavailable");
    } finally {
      if (stillCurrent()) {
        $("compile-button").disabled = false;
        if (!$("problems-panel").hidden) $("problems-panel").scrollIntoView({ block: "nearest", behavior: "instant" });
        else if (!$("gallina-panel").hidden) $("compile-summary").scrollIntoView({ block: "nearest", behavior: "instant" });
      }
    }
  }

  function contractActions(error, stillCurrent) {
    const actions = element("div", "contract-actions");
    const jump = element("button", "text-button", `Show ${error.clause} on line ${error.line}`);
    jump.type = "button";
    jump.addEventListener("click", () => {
      if (!stillCurrent()) return;
      revealSource({
        start: compilerPositionToLsp(error.line, error.column),
        end: compilerPositionToLsp(error.line, error.column + error.clause.length),
      });
    });
    actions.append(jump);
    if (error.correction) {
      const repair = element("button", "text-button", `Run ${error.correction.expression}`);
      repair.type = "button";
      repair.addEventListener("click", () => {
        if (!stillCurrent()) return;
        setConsoleExpression(error.correction);
        return evaluate();
      });
      actions.append(repair);
    }
    return actions;
  }

  async function evaluate(event) {
    event?.preventDefault();
    const captured = captureSnapshot();
    const expression = $("expression").value;
    const valueType = $("value-type").value;
    if (!expression.trim()) {
      clearEvaluation("Enter an expression to evaluate.");
      $("expression").focus();
      return;
    }
    const ticket = tickets.next("evaluate");
    const stillCurrent = () =>
      tickets.isCurrent("evaluate", ticket, captured) &&
      expression === $("expression").value &&
      valueType === $("value-type").value;
    selectTab("console");
    syncDraft();
    $("intro-run").disabled = $("evaluate-button").disabled = true;
    $("console-result").replaceChildren(
      element("p", "muted-message", "Evaluating the expression against the current source\u2026")
    );
    setActivity("Evaluating\u2026");
    try {
      const [result, sourceHash] = await Promise.all([
        requestApi("/api/evaluate", { source: captured.text, expression, valueType }),
        sha256Hex(captured.text),
      ]);
      if (!stillCurrent()) return;
      if (result.sourceHash !== sourceHash) {
        throw new Error("The evaluation response does not match the requested source.");
      }
      const card = element("div", `result-card${result.ok ? "" : " error"}`);
      card.append(
        element("p", "result-caption", result.ok ? "COMPILE-TIME RESULT" : "EVALUATION REFUSED")
      );
      card.append(element("p", "result-expression", `\u203a ${expression}`));
      card.append(element("p", "result-value", result.ok ? result.value : errorText(result.error)));
      if (result.ok) card.append(element("div", "result-type", `: ${result.valueType}`));
      else if (result.error?.clause) card.append(contractActions(result.error, stillCurrent));
      $("console-result").replaceChildren(card);
      setActivity(result.ok ? "Compile-time value ready" : "Compiler refused the expression");
    } catch (error) {
      if (!stillCurrent()) return;
      const card = element("div", "result-card error");
      card.append(
        element("p", "result-caption", "EVALUATION UNAVAILABLE"),
        element("p", "result-value", error.message)
      );
      $("console-result").replaceChildren(card);
      setActivity("Evaluation unavailable");
    } finally {
      if (stillCurrent()) {
        $("intro-run").disabled = $("evaluate-button").disabled = false;
        if (!$("console-panel").hidden) $("console-result").scrollIntoView({ block: "nearest", behavior: "instant" });
      }
    }
  }

  async function format() {
    if (state.editorServices !== true) return;
    const captured = captureSnapshot();
    $("format-button").disabled = true;
    try {
      const edits = await requestLanguageService(
        "textDocument/formatting",
        { options: { tabSize: 4, insertSpaces: true } },
        captured
      );
      if (!isCurrentSnapshot(captured)) return;
      if (!edits) {
        setActivity("Formatting unavailable; check the connection");
        return;
      }
      if (!edits.length) {
        setActivity("No formatting edit returned");
        return;
      }
      const editsFromEnd = edits
        .map((edit) => ({
          start: lspPositionToOffset(captured.text, edit.range.start),
          end: lspPositionToOffset(captured.text, edit.range.end),
          text: edit.newText,
        }))
        .sort((left, right) => right.start - left.start);
      let text = captured.text;
      for (const edit of editsFromEnd) {
        text = text.slice(0, edit.start) + edit.text + text.slice(edit.end);
      }
      replaceBuffer(text, "holdfast-format");
      setActivity("Canonical formatting applied");
    } finally {
      updateEditorServiceControls();
    }
  }

  $("source-fallback").addEventListener("input", () =>
    sourceChanged($("source-fallback").value)
  );
  $("source-fallback").addEventListener("selectionchange", () => {
    if (state.editor) return;
    const source = $("source-fallback");
    const offset = source.selectionDirection === "backward" ? source.selectionStart : source.selectionEnd;
    const position = offsetToLspPosition(source.value, offset);
    $("cursor-position").textContent = `Ln ${position.line + 1}, Col ${position.character + 1}`;
    sourceSelectionChanged();
  });
  $("console-function").addEventListener("change", selectConsoleFunction);
  $("expression").addEventListener("input", () => {
    state.automaticExpression = null;
    state.resultTypeOverride = false;
    renderConsoleArguments();
    clearEvaluation("Expression changed. Select Run to update the result.");
  });
  $("value-type").addEventListener("change", () => {
    state.resultTypeOverride = true;
    clearEvaluation("Result type changed. Select Run to update the result.");
  });
  $("evaluate-form").addEventListener("submit", evaluate);
  $("review-proofs").addEventListener("click", () => {
    selectTab("problems");
    $("problems-tab").focus();
    $("unchecked-proofs").scrollIntoView({ block: "nearest", behavior: "instant" });
  });
  $("intro-run").addEventListener("click", () => {
    selectTab("console");
    $("evaluate-form").requestSubmit();
  });
  $("compile-button").addEventListener("click", compile);
  $("format-button").addEventListener("click", format);
  $("reconnect-button").addEventListener("click", connect);
  $("check-authoring").addEventListener("click", checkAuthoring);
  if ($("quick-check-style")) {
    $("quick-check-style").addEventListener("click", () => {
      if ($("source-advanced-menu")) $("source-advanced-menu").open = false;
      selectTab("authoring");
      void checkAuthoring();
    });
  }
  $("apply-binding-preview").addEventListener("click", () => {
    const preview = state.bindingPreview;
    if (
      !canCheckStyle() ||
      !preview ||
      !isCurrentSnapshot(preview.captured) ||
      preview.candidate !== state.bindingRepair ||
      preview.candidate === state.text
    ) {
      clearAuthoring("Check style again for a preview of the current source.");
      return;
    }
    replaceBuffer(preview.candidate, "holdfast-binding-preview");
    setActivity("Explicit binding preview applied; undo is available");
  });
  $("undo-buffer").addEventListener("click", () => {
    if ($("source-advanced-menu")) $("source-advanced-menu").open = false;
    const previous = state.lastBufferEdit;
    if (!previous || previous.after !== state.text) return;
    if (previous.inEditor && state.editor) state.editor.trigger("holdfast-buffer-undo", "undo", null);
    else setSource(previous.before);
    state.lastBufferEdit = null;
    $("undo-buffer").disabled = true;
    setActivity("Prior source buffer restored");
  });
  $("refresh-outline").addEventListener("click", refreshOutline);
  $("inspect-symbol").addEventListener("click", () => inspectSymbol());
  $("show-hints").addEventListener("change", updateEditorServiceControls);
  $("show-semantics").addEventListener("change", updateEditorServiceControls);
  function saveSource() {
    if ($("source-advanced-menu")) $("source-advanced-menu").open = false;
    download(state.text, "playground.hf");
    state.downloaded = state.text;
    syncDraft();
    setActivity("Source download requested");
  }
  $("save-source").addEventListener("click", saveSource);
  $("download-source").addEventListener("click", saveSource);
  $("new-program").addEventListener("click", () => loadExample("new"));
  $("toggle-source").addEventListener("click", () => {
    expandSource($("toggle-source").getAttribute("aria-expanded") !== "true");
  });
  $("keep-draft").addEventListener("change", () => {
    if (!$("keep-draft").checked) removeDraft();
    syncDraft();
  });
  $("restore-draft").addEventListener("click", () => {
    const draft = state.pendingDraft;
    if (!draft || (!$("edited-source").hidden && !window.confirm("Replace your edits with the stored draft?"))) return;
    state.pendingDraft = null;
    state.checkedAssertions = null;
    expandSource(true);
    setSource(draft.text);
    setConsoleExpression(draft, { override: true });
    $("keep-draft").checked = true;
    clearEvaluation();
    selectTab("console");
    setActivity("Draft restored");
  });
  $("discard-draft").addEventListener("click", () => {
    if (removeDraft()) {
      state.pendingDraft = null;
      syncDraft();
      setActivity("Draft discarded");
    }
  });
  $("download-output").addEventListener("click", () => {
    if (!state.gallina) return;
    download(state.gallina, "playground.v");
    setActivity("Gallina download requested");
  });
  $("examples").addEventListener("change", () => {
    loadExample($("examples").value);
  });
  let copyFeedbackTimer = null;
  $("copy-output").addEventListener("click", async () => {
    try {
      await navigator.clipboard.writeText(state.gallina);
      const copyBtn = $("copy-output");
      const label = copyBtn.querySelector?.("span") || copyBtn;
      clearTimeout(copyFeedbackTimer);
      copyBtn.classList?.add("is-copied");
      label.textContent = "Copied!";
      copyFeedbackTimer = setTimeout(() => {
        copyBtn.classList?.remove("is-copied");
        label.textContent = "Copy output";
      }, 1800);
      setActivity("Gallina output copied");
    } catch {
      setActivity("Clipboard unavailable; select the output to copy it");
    }
  });
  document.querySelectorAll("[data-load-example]").forEach((button) => {
    button.addEventListener("click", (event) => {
      if (button.tagName === "A") {
        if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
        event.preventDefault();
      }
      const key = button.getAttribute("data-load-example");
      if (key && EXAMPLES[key]) {
        loadExample(key, { scrollIntoView: true });
      }
    });
  });
  for (const menu of [$("nav-more"), $("source-advanced-menu")]) {
    if (!menu) continue;
    document.addEventListener("click", (event) => {
      if (menu.open && (!menu.contains(event.target) || event.target.closest?.("a"))) menu.open = false;
    });
    menu.addEventListener("keydown", (event) => {
      if (event.key !== "Escape" || !menu.open) return;
      menu.open = false;
      menu.querySelector("summary").focus();
    });
  }
  const tabs = [...document.querySelectorAll("[data-tab]")];
  tabs.forEach((button) => {
    button.addEventListener("click", () => selectTab(button.dataset.tab));
    button.addEventListener("keydown", (event) => {
      const index = tabs.indexOf(button);
      let nextTab;
      if (event.key === "ArrowRight") nextTab = tabs[(index + 1) % tabs.length];
      else if (event.key === "ArrowLeft") nextTab = tabs[(index + tabs.length - 1) % tabs.length];
      else if (event.key === "Home") nextTab = tabs[0];
      else if (event.key === "End") nextTab = tabs[tabs.length - 1];
      if (nextTab) {
        event.preventDefault();
        selectTab(nextTab.dataset.tab);
        nextTab.focus();
      }
    });
  });
  document.addEventListener("keydown", (event) => {
    if (
      (event.ctrlKey || event.metaKey) &&
      event.key === "Enter" &&
      !state.editor?.hasTextFocus()
    ) {
      event.preventDefault();
      if ($("evaluate-form").contains(event.target)) evaluate();
      else compile();
    }
    if (
      event.shiftKey &&
      event.altKey &&
      event.key.toLowerCase() === "f" &&
      !state.editor?.hasTextFocus()
    ) {
      event.preventDefault();
      format();
    }
  });
  window.addEventListener("pagehide", () => {
    syncDraft();
    clearTimeout(state.compilerWatchTimer);
    if (state.sessionId) closeSession(state.sessionId, { keepalive: true });
  });
  window.addEventListener("pageshow", (event) => {
    if (event.persisted) void connect();
  });

  if (topbar && typeof window !== "undefined" && typeof window.addEventListener === "function") {
    const syncTopbarScroll = () => {
      topbar.classList?.toggle("is-scrolled", (window.scrollY || 0) > 12);
    };
    window.addEventListener("scroll", syncTopbarScroll, { passive: true });
    syncTopbarScroll();
  }

  if (typeof window !== "undefined" && typeof window.IntersectionObserver === "function") {
    const navLinks = [...document.querySelectorAll(".topbar-nav a.nav-item")];
    const sectionsByLink = new Map(
      navLinks.map((link) => [link, $(link.hash.slice(1))?.closest("main > section[id]")])
    );
    const navigationSections = new Set([...sectionsByLink.values()].filter(Boolean));
    if (navigationSections.size) {
      const sectionObserver = new window.IntersectionObserver(
        (entries) => {
          for (const entry of entries) {
            if (!entry.isIntersecting) continue;
            navLinks.forEach((link) => {
              link.classList?.toggle("active", sectionsByLink.get(link) === entry.target);
            });
          }
        },
        { rootMargin: "-28% 0px -60% 0px" }
      );
      navigationSections.forEach((section) => sectionObserver.observe(section));
    }
  }

  offerDraft();
  updateActiveExampleUi(state.exampleName);
  renderSuggestions(initialExample.suggestions);
  updateEditorServiceControls();
  void connect();
  void loadEditor();
  document.querySelectorAll(".compact-code code").forEach((codeElement) => {
    try {
      codeElement.innerHTML = highlightHoldFastCodeHtml(codeElement.textContent || "");
    } catch {
      // Keep the raw code text if decorative card highlighting fails.
    }
  });
}

if (typeof document !== "undefined") {
  initPlaygroundUi();
}
