// SPDX-License-Identifier: Apache-2.0
import { MAX_SOURCE_BYTES, MAX_LITERAL_DIGITS } from "./compiler/scalar.mjs";
import { DOCUMENT_URI, MAX_CONSOLE_EXPRESSION_BYTES, utf8Bytes, sha256Hex, HoldFastError } from "./compiler/source.mjs";
import { tokenizePureSource, PureParser, parsePureModule } from "./compiler/pure-parser.mjs";
import { checkPureCallArguments } from "./compiler/pure-eval.mjs";
import { possibleBindingRepair } from "./compiler/authoring.mjs";
import { HOLDFAST_GRAMMAR } from "./compiler/grammar.mjs";
import { parseMathSyntax } from "./compiler/math-parser.mjs";
import { projectGrammarSemanticTokens } from "./compiler/tokens.mjs";
import { HOLDFAST_LEXICAL_PATTERNS, buildHoldFastMonarchLanguage, highlightHoldFastCodeHtml } from "./compiler/highlight.mjs";
import { browserApi } from "./compiler/browser.mjs";

export { browserApi, sha256Hex, HOLDFAST_GRAMMAR, projectGrammarSemanticTokens,
  HOLDFAST_LEXICAL_PATTERNS, buildHoldFastMonarchLanguage, highlightHoldFastCodeHtml };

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
        parseMathSyntax(state.text).module?.declarations.some(decl =>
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
