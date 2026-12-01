# Formalizing P vs NP in Lean 4 with mathlib

`PNP.lean` is a mathlib-based formalization. The Lake project in `pnp-mathlib/`
pins a mathlib revision compatible with the installed Lean 4.36 toolchain.

To keep the build small, the file does **not** import all of mathlib. It imports
`Mathlib.Algebra.Polynomial.Eval.Defs` and `Mathlib.Data.List.GetD` and uses
mathlib for:

- `Set`: `Language := Set Word`, plus `PClass` and `NPClass` as sets of languages.
- `Polynomial ℕ`: `TimeBound`, the polynomial running-time bounds.
- mathlib's polynomial evaluation lemmas and simplifier.
- list `getD` lemmas for indexed words.

## What is in it

- `TM`: a deterministic single-tape Turing machine (finite states `Fin n`,
  transition function, start/accept/reject states).
- `init`, `step`, `run`, `acceptsIn`, `outputIn`: operational semantics;
  the machine stops changing its configuration once it reaches a halting state.
- `boutputIn`: the bounded transducer output, read from fixed absolute tape
  indices so that every output bit has a direct circuit representation.
- `DTM`, `DConfig`, `Dinit`, `Dstep`, `Drun`, `Dboutput`, and `DboutputUpTo`: a
  composable transducer model with a read-only input word, an append-only output
  word, and a two-way infinite work tape.  `DAction` carries optional head
  movements (`none` means stay put) and the optional work-tape write, so ordinary
  subroutine constructions can keep auxiliary data.  Its `handoff` instruction resets the input to the current
  output, clears the output, and blanks the work tape, which is exactly what
  sequential composition needs.  The original decider model and all
  circuit-compilation lemmas remain unchanged.
- `DPolyTimeComputable`: polynomial-time computability in the composable model,
  with separate time and length polynomials.  The output-length polynomial is an
  upper bound, not an exact equality, so variable-length splitters such as
  `dropFirstUnary` and `firstUnaryCode` are admitted.
- `Dcompose`, `liftFirst`, and `liftSecond`: the sequential-composition machine
  and the two phase-simulation invariants.  A first-phase halting step performs
  the handoff; subsequent steps mirror the second machine.
- `theorem DPolyTimeComputableClosedUnderComposition`: proved sequential closure
  in the composable model.  The first machine's first halt is located with
  `Nat.find`; freezing lemmas show its output is unchanged up to the full time
  bound, and the handoff gives the second machine a clean input.
- `DIdTM` and `dPolyTimeComputable_id`: the first concrete subroutine in the
  composable model, copying the read-only input to the output in linear time.
  Its proofs exercise the boundary-aware input reader and the stay-put movement
  option.
- `DAppendTM` and `dPolyTimeComputable_append`: a second concrete subroutine,
  copying the input and then emitting a fixed suffix.  Its fixed-suffix phase
  uses `Option`-valued head movements to stay put while reading the suffix from
  the machine's finite control.
- `DPrependTM` and `dPolyTimeComputable_prepend`: a fixed-prefix emitter followed
  by an input-copy phase.
- `DConstTM` and `dPolyTimeComputable_const`: a fixed-word emitter that ignores
  its input.
- `DUnaryLengthTM` and `dPolyTimeComputable_unary_length`: a length-dependent
  subroutine computing `replicate x.length true ++ [false]`.  It copies the
  input, uses the handoff instruction to make that copy the new input, and then
  emits one `true` per bit.
- `dPolyTimeComputable_var_encoding_length`: composition of the prefix and
  unary-length subroutines, producing the encoding of a variable whose index is
  the input length.
- `Formula.dPolyTimeComputable_var_encoding`, `not_encoding`, `and_encoding`,
  and `or_encoding`: concrete transducers for the formula constructors.  Because
  the encoding is prefix-based, every constructor is a fixed-tag prepend; for
  binary connectives the pair format is `f.encode ++ g.encode`.
- `Formula.unaryIndexEncode` and `dPolyTimeComputable_unaryIndexEncode`: turn a
  unary index code `1^i 0` directly into `(var i).encode`.  This works because
  `Formula.encodeNat i` is exactly that unary code, so only the variable tag is
  prepended; it supplies the encoded literals needed by Tseitin constraints.
- Constant formula encodings and the `.andConst`, `.orConst`, and `.notFormula`
  combinators for `DPolyTimeComputable`, which assemble fixed clause shapes
  around computed literal encodings.
- `DNotBitsTM` and `dPolyTimeComputable_bitwise_not`: a linear-time transducer
  that complements every input bit.
- `DDoubleTM` and `dPolyTimeComputable_double`: a linear-time transducer for
  `x ↦ x ++ x`.  It copies the input, rewinds using the two-way input head, and
  copies it again while appending.
- `DLengthPrefixTM` and `dPolyTimeComputable_length_prefix`: a linear-time
  transducer for `x ↦ encodeNat |x| ++ x`, where the prefix is unary.  It emits
  the length while scanning, rewinds, and then copies the original input.
- `DPadTM` and `dPolyTimeComputable_pad`: a linear-time transducer for
  `x ↦ x ++ replicate |x| false`, giving a canonical fixed-length padding whose
  output length depends only on `|x|`.
- `DMapTM` and `dPolyTimeComputable_map`: a generic linear-time transducer for
  applying any fixed Boolean function pointwise, `x ↦ x.map g`.  The earlier
  bitwise-complement transducer is a special case.
- Closure corollaries for `DPolyTimeComputable`: `.map`, `.double`, `.pad`,
  `.append`, `.prepend`, and `.copyMap`.  They turn the concrete subroutines
  into reusable combinators for assembling larger formula transformations.
- `DCopyMapTM` and `dPolyTimeComputable_copy_map`: a copy-and-map transducer for
  `x ↦ x ++ x.map g`, generalizing both self-concatenation and fixed padding.
- `DInsertSelfTM` and `dPolyTimeComputable_insert_self`: a transducer for
  `x ↦ x ++ y ++ x`, with an arbitrary fixed word `y` inserted between two
  copies of the input.  Its closure corollary is
  `DPolyTimeComputable.insertSelf`.
- `unarySwap`, `DUnarySwapTM`, and `dPolyTimeComputable_unary_swap`: a linear-time
  transducer that moves an initial run of `true` bits behind the first `false`
  and the remaining suffix; on an all-`true` word it returns the input unchanged.
  This gives `DPolyTimeComputable.unarySwapPrefix` for rearranging a unary prefix
  produced by an earlier subroutine.  The machine uses an explicit `start` state
  so that the boundary reader cannot mistake the left boundary for the end of
  the input.
- `unarySub`, `DUnarySubTM`, and `dPolyTimeComputable_unary_sub`: a linear-time
  transducer for subtracting the second unary counter from the first.  The
  machine counts the leading `true` run on its work tape, consumes the second
  run after the separator, emits the difference, and finally pads the output to
  length `|x| + 1`.  It uses work-tape cell `0` as a boundary sentinel so that a
  zero-origin mark block can be rewound unambiguously.  This gives
  `DPolyTimeComputable.unarySubPrefix` for subtracting a unary prefix produced
  by an earlier subroutine.
- `dPolyTimeComputable_and_self_var_length`,
  `dPolyTimeComputable_or_self_var_length`, and
  `dPolyTimeComputable_not_var_length`: bounded formula-building examples obtained
  by composing the constructor transducers with the variable-index and doubling
  subroutines.
- `insertVarTagTotal`, `DInsertVarTagTM`, and
  `dPolyTimeComputable_insertVarTagTotal`: insert the variable tag `[false, false]`
  after the first `false` bit.  On `encodeNat i ++ encodeNat j` this produces
  `encodeNat i ++ [false, false] ++ encodeNat j`, the raw pair format needed by
  two-variable literal clauses.
- `insertNotVarTagTotal`, `DInsertNotVarTagTM`, and
  `dPolyTimeComputable_insertNotVarTagTotal`: insert the negated-variable tag
  `[false, true, false, false]` after the first `false` bit.  On
  `encodeNat i ++ encodeNat j` this produces the separator for a negated second
  literal.
- `pairVarVarEncode`, `pairVarNotVarEncode`, `pairNotVarVarEncode`, and
  `pairNotVarNotVarEncode`: fixed-prefix wrappers around the two insertion
  transducers.  Each maps a pair of unary codes to the encoding of one of the
  literal-disjunction shapes occurring in Tseitin constraints, and each has a
  proved `DPolyTimeComputable` theorem.
- `Circuit.encode`, `Circuit.decodeCircuit`, and `Circuit.encode_injective`: a
  prefix code for circuits with a fuel-bounded parser.  The parser is proved to
  invert `encode` on every circuit and suffix, which makes the circuit word a
  canonical intermediate representation for the Cook–Levin assembly.
- `constTrueConstraintEncode` and `constFalseConstraintEncode`: concrete
  DTM-computable encoders for the constant-node constraint forms, proved correct
  on unary index codes.
- `varNodeConstraintEncodeFromPair`, `notNodeConstraintEncodeFromPair`,
  `andNodeConstraintEncodeFromTriple`, and `orNodeConstraintEncodeFromTriple`:
  pure encoders for the non-constant Tseitin constraint shapes from concatenated
  unary index codes, each proved correct against `nodeConstraintFormula`.  All
  four non-constant encoders now have proved `DPolyTimeComputable` realizations:
  `varNodeConstraintDTMObligation_proved`,
  `notNodeConstraintDTMObligation_proved`,
  `andNodeConstraintDTMObligation_proved`, and
  `orNodeConstraintDTMObligation_proved`.  The triple encoders use
  `firstUnaryCode`/`dropFirstUnary` to select the needed index pairs.
- `DDropFirstUnaryTM`, `DDropFirstUnaryTM_output`, `DDropFirstUnaryTM_halts`,
  and `dPolyTimeComputable_dropFirstUnary`: a concrete linear-time transducer that
  skips the leading unary code and emits the remainder.  It is proved correct on
  every input and packaged as a `DPolyTimeComputable` function using the relaxed
  output-length bound.
- `DFirstUnaryCodeTM`, `DFirstUnaryCodeTM_output`, `DFirstUnaryCodeTM_halts`,
  and `dPolyTimeComputable_firstUnaryCode`: the complementary linear-time
  transducer that emits the leading unary code, including its terminator.
- `DFirstTwoCodesTM` and `DFirstThirdCodesTM`: concrete linear-time transducers
  for the first two codes and the first-and-third codes of a concatenated unary
  triple.  Their output, halting, and length lemmas give
  `dPolyTimeComputable_firstTwoCodes` and `dPolyTimeComputable_firstThirdCodes`;
  composing the drop machine twice gives `dPolyTimeComputable_thirdCode`.
  These splitters feed the and/or triple constraint encoders.
- `DPolyTimeComputableClean`, `DPolyTimeComputableClean.of_machine`,
  `DPolyTimeComputableCleanAppend`, and `DPolyTimeComputableClean_prepend`: a
  stronger transducer predicate for machines that neither hand off nor touch the
  work tape.  Such subroutines can be rerun on the same original input; the
  append controller resets the input head between phases.  `headReset` is now
  propagated through `Dcompose` and `Dappend`, and clean witnesses are proved for
  the constant, tag-insertion, splitter, and truncating two-code transducers.
  In particular `DTrunc2VarTagTM` and `DTrunc2NotVarTagTM` compute
  `insertVarTagTotal (firstTwoCodes z)` and
  `insertNotVarTagTotal (firstTwoCodes z)` directly, giving clean witnesses for
  the two-code pair encoders used by the and/or constraints.  Direct
  truncating three-code transducers `DTrunc3VarTagTM` and
  `DTrunc3NotVarTagTM` also compute
  `insertVarTagTotal (firstThirdCodes z)` and
  `insertNotVarTagTotal (firstThirdCodes z)`, giving clean witnesses for the
  first-third pair encoders.  With those and the clean splitters, all four
  non-constant node-constraint DTM obligations are proved.
- `DVarNodePairTM`, `DVarNodePairTM_full`, and
  `dPolyTimeComputable_varNodeConstraintEncodeFromPair`: a concrete linear-time
  transducer that emits both Tseitin pair constraints for a variable node from
  one concatenated unary index pair.  It emits the constant pair prefixes,
  copies the pair twice with distinct insertion tags, and is proved to halt with
  the exact expected output.  `varNodeConstraintDTMObligation_proved` therefore
  discharges the variable-node DTM obligation.
- `DNotNodePairTM`, `DNotNodePairTM_full`, and
  `dPolyTimeComputable_notNodeConstraintEncodeFromPair`: the analogous linear-time
  transducer for negation nodes.  It swaps the two insertion tags relative to
  the variable-node machine and is proved correct and polynomially bounded;
  `notNodeConstraintDTMObligation_proved` discharges the negation-node obligation.
- `NodeDesc` and `nodeConstraintEncode`: a compact word description of one
  Tseitin constraint.  `nodeDescOfCircuit` supplies the descriptor of a circuit
  node, and `nodeConstraintFormula_nodeDescOfCircuit` proves that the assembled
  formula encoding is exactly `tseitinConstraint`.  This isolates the
  constraint-assembly step from the machine that will enumerate circuit nodes.
  `dPolyTimeComputable_nodeConstraintEncode` now proves that this total
  descriptor encoder is polynomial-time computable in the composable DTM model.
  The machine uses a boundary-marker dispatcher: after the initial marker step it
  recognizes the six valid descriptor prefixes, copies the remaining unary codes
  into a clean handoff, runs the corresponding verified branch transducer, and
  rejects every malformed prefix to the empty word.  The branch proofs combine
  the to-entry lemmas with the generic lift/halt/output lemmas, and the global
  polynomial bounds are obtained by composing the six branch time and length
  bounds with the dispatcher's linear overhead.
- `DPolyTimeComputableClean` witnesses for the identity, constant-node, pair,
  truncating, and node-from-pair encoders.  These machines never hand off and
  leave the work tape untouched, so they can be rerun on the same input inside a
  larger controller; `dPolyTimeComputableClean_id`, the clean constant encoders,
  and the clean var/not/and/or node encoders are now proved.
- `DFirstUnaryTM` and `dPolyTimeComputableClean_firstUnaryCode`: a clean
  linear-time transducer that copies only the first unary code and ignores any
  trailing descriptor data.  It is used by the constant-node branches of the
  descriptor dispatcher.
- `DDescDispatchTM`, `liftDispatch`, `haltLiftDispatch`,
  `Dstep_DDescDispatchTM_branch`, and `Drun_DDescDispatchTM_branch`: a
  hand-built finite-state dispatcher that copies the suffix after a descriptor
  tag into a clean handoff input and then runs one of six branch machines.  The
  step and run lemmas are proved, including halting normalization and the
  reject/freezing cases.  This is the reusable controller for assembling
  `nodeConstraintEncode` from the verified branch witnesses.
- `NodeDescSeq`, `parseNodeDescSeq`, and `nodeConstraintSeqEncode`: a terminated
  sequence of node descriptors that assembles to the encoding of
  `andMany (tseitinConstraints c)`.  `nodeConstraintSeqEncode_singleton` records
  the one-descriptor special case.  `Circuit.parseNat_spec`,
  `parseNat2_spec`, `parseNat3_spec`, `parseNodeDescRest_spec`, and
  `parseNodeDescSeq_spec` prove the converse parser property: every successful
  parse identifies the canonical encoded prefix.  `andMany_encode_length_le`,
  `nodeConstraintSeqEncode_length_le_poly`, and
  `tseitinAssemble_length_le_poly` give the corresponding polynomial output
  bounds.  `tseitinDescEncode` and `tseitinAssemble` add the output-variable
  index and reconstruct the full `tseitinFormula`.
- `npReductionCoreTseitin` and `npReductionAssemblerTseitin`: a richer pure
  decomposition where the core already carries the Tseitin descriptors and the
  assembler rebuilds the fixed-length SAT instance from them.
  `NPReductionDTMSubroutineObligation_of_tseitin` reduces the DTM obligation to
  polynomial-time computability of these two functions.
- `npReductionCoreDAG` and `npReductionAssemblerDAG`: the sharing-aware variant,
  where the core emits only a unary length plus the DAG descriptors.  Unlike
  `Circuit.encode`, the descriptor sequence is polynomial in `c.size`, as shown
  by `tseitinDescEncode_length_le`.  `npReductionCoreDAG_length_le_poly` gives
  the corresponding polynomial bound for the whole core with respect to
  `npReductionDAGPoly`, and `npReductionAssemblerDAG_length_le_poly` gives the
  matching polynomial bound for the fixed-length assembler output.
  `NodeDescSeq.encode_injective` and
  `nodeDescSeqOfCircuit_nodup` provide parser uniqueness and distinctness of the
  enumerated nodes.  `NPReductionDTMSubroutineObligation_of_dag` reduces the DTM
  obligation to these two functions.
- `npReductionFixedFromCircuit`, `npReductionCore`, and `npReductionAssembler`:
  a pure decomposition of `npReductionFixed`.  The core emits a unary output
  length followed by the encoded verifier circuit; the assembler parses that
  representation and rebuilds the fixed-length SAT instance.
  `npReductionAssembler_core` proves the round trip, and
  `NPReductionDTMSubroutineObligation_of_canonical` reduces the remaining DTM
  obligation to polynomial-time computability of these two functions.
- `DTMPolyTimeBridge`: an explicit proposition connecting the composable model
  to the concrete TM model used by `Reducible`.  It is not assumed.
- `InP L`: a Turing machine **halts on every input** within a polynomial time
  bound and decides `L`.
- `InNP L`: a polynomial-time verifier **halts on every input/certificate pair**
  and accepts some polynomially bounded certificate exactly when `x ∈ L`.
- `theorem inP_subset_inNP`: the provable inclusion `P ⊆ NP`.
- `PClass`, `NPClass : Set Language`, with
  `PEqualsNP : Prop := PClass = NPClass` and the equivalent inclusion statement
  `PEqualsNP_iff_inclusion`.
- `Reducible`, `NPHard`, `NPComplete`, and a conditional version of Cook's
  theorem (`NPComplete_in_P_implies_PEqualsNP`) assuming the standard closure
  of P under polynomial-time reductions (see section 9 for the P/poly analogue,
  which is proved).

## Section 7: the 3b route (P ≠ NP via P/poly)

This section starts the disproof route:

- `Circuit`: a Boolean circuit with indexed input variables.
- `Circuit.eval`, `Circuit.nodes`, and a sharing-aware `Circuit.size` that counts
  distinct subcircuits; `Circuit.treeSize` is retained only for comparison.
- `CircuitFamily`, `PolySize`, and `InPPoly`: P/poly as polynomial-size Boolean
  circuit families.
- `TMCompilesToPolyCircuits`: the standard simulation lemma stating that every
  polynomially clocked TM has an equivalent polynomial-size circuit family.
  It is now proved as `tmCompilesToPolyCircuits`.
- `P_subset_PPoly`: the earlier conditional form; `P_subset_PPoly_unconditional`
  derives `P ⊆ P/poly` from the proved compilation theorem.
- `NPNotInPPoly`: the needed lower bound, i.e. some NP language has no
  polynomial-size circuits.
- `NP_not_in_PPoly_implies_not_PEqualsNP`: the conditional implication;
  `NPNotInPPoly_implies_not_PEqualsNP` is the final form with the compilation
  theorem discharged.

The concrete NP lower bound is still open; the Lean file formalizes the implication.

## Section 8: bounded simulation and circuit unrolling

This section starts the construction of `TMCompilesToPolyCircuits`:

- `BConfig`: a bounded configuration with state, head position, and tape vector.
- `binit`, `bhalt`, `bstep`, `bnext`, `brun`, `bacceptsIn`: the bounded machine
  semantics; `bnext` freezes on halting states.
- `SimBits`: circuits representing a bounded configuration bit-by-bit, with
  `SimBits.nodes`/`SimBits.size` counting distinct subcircuits.
- `initBits`, `stepBits`, `unrollBits`, `acceptCircuit`: the actual polynomial
  unrolling construction.
- `StepBitsCorrect`: the local correctness obligation for one transition
  circuit.
- `stepBitsCorrect`: proved theorem — `stepBits` correctly implements one
  bounded transition, including the halting freeze.
- `unrollBits_correct`: proved theorem — correctness of every transition
  circuit implies correctness of the whole unrolled run.
- `cellAt`, `cellAt_step_right`, `cellAt_step_left`: absolute tape-cell indexing
  and one-step shift lemmas for the original TM.
- `Simulates`: the invariant relating an original configuration after `s` steps
  to a bounded configuration whose window has radius `t`.
- `simulates_init`, `simulates_step`, `simulates_more`, `simulates_run_init`:
  proved induction connecting the original and bounded runs for `s ≤ t`.
- `brunsLikeTM`: proved theorem — `BRunsLikeTM`; the bounded run agrees with the
  original TM on every clocked window.
- `step_rel_bound`: proved theorem — one transition introduces only
  polynomially many new distinct circuit nodes (`stepRelBound`).
- `initBits_size_bound`, `stepBits_size_bound`, `unrollBits_size_bound`: proved
  size induction for the unrolled configuration bits.
- `initPoly`, `stepPoly`, `unrollPoly`: mathlib polynomials witnessing the
  size bounds, with `stepPoly` bounding `stepRelBound`.
- `UnrollPolySize`: the size obligation, now discharged by `unrollPolySize`.
- `bounded_unroll_implies_TMCompiles`: proved theorem — the unrolling
  construction gives TM-to-circuit compilation.
- `tmCompilesToPolyCircuits`: the resulting unconditional compilation theorem.

So the original single hypothesis has been decomposed into localized proof
obligations: transition correctness, bounded-run agreement, and polynomial size
are all discharged.  The only open hypothesis in the 3b route is the concrete
NP lower bound `NPNotInPPoly`.

## Section 9: reductions and P/poly closure

The reduction definitions are placed after the bounded-output definition because
`PolyTimeComputable` uses `boutputIn`.

- `Circuit.substVars` replaces input variables by arbitrary circuits.
- `Circuit.eval_substVars` proves that substituting circuits is equivalent to
  evaluating the original circuit on the list of substituted bit values.
- `Circuit.substTop`, `Circuit.nodes_substVars_subset`, and
  `Circuit.size_substVars_le`: a sharing-aware size bound showing that
  substitution multiplies size by a polynomial bound on the inserted circuits.
- `reductionBits`: compiles each bit of a polynomial-time transducer output into
  a circuit, using the already proved `unrollBits_correct`.
- `reductionBits_eval`, `reductionBits_size_le`: correctness and polynomial-size
  bounds for those output-bit circuits.
- `pPolyClosedUnderReductions`: proved theorem — `P/poly` is closed under
  polynomial-time many-one reductions.  It composes the circuit family for the
  target language with the compiled transducer bit circuits.

## Section 10: concrete SAT target

To make the lower bound concrete:

- `Formula`: propositional formulas over numbered variables.
- `Formula.eval` and `Formula.encode`: Boolean semantics and a prefix encoding
  as words.
- `Formula.trueFormula`, `Formula.falseFormula`, `Formula.toCircuit`,
  `toCircuit_eval`, `toCircuit_maxVar_le`, `toCircuit_sat_iff`,
  `toCircuit_treeSize`, `toCircuit_size_le_formulaSize`, `toCircuit_vars`, and
  `Formula.tseitin_encode_length_le_poly`: the reverse bridge from formulas back
  to circuits, preserving evaluation, satisfiability, variable bounds,
  structural size, and polynomial Tseitin output length.
- `Circuit.size_le_treeSize`: the sharing-aware circuit size never exceeds the
  structural tree size.
- `Formula.ofCircuit` and `Formula.ofCircuit_eval`: a direct circuit-to-formula translation preserving
  evaluation.  It is a tree expansion, not the polynomial-size Tseitin
  translation.
- `Circuit.maxVar` and `Circuit.eval_eq_of_agree_on_vars`: circuit evaluation
  only depends on input bits up to the largest variable used.
- `Formula.ofCircuit_maxVar_le`, `circuit_formula_mem_SAT_of_eval_true`,
  `formula_mem_SAT_ofCircuit_eval_true`, and `circuit_formula_SAT_iff`:
  evaluation-preserving circuit-to-formula translation gives an exact
  satisfiability equivalence with SAT.  This translation is a tree expansion;
  see section 12 for the polynomial-size Tseitin translation.
- `SAT`: the language of encoded satisfiable formulas.
- `Formula.mem_SAT_iff_sat`, `Formula.sat_iff_tseitin_toCircuit`, and
  `Formula.mem_SAT_iff_tseitin_toCircuit`: ordinary SAT witnesses are equivalent
  to satisfiability of the Tseitin translation of the formula's structural
  circuit.
- `Formula.mem_SAT_of_eval_true`, `sat_var_zero`, and `sat_tautology`: basic
  SAT membership checks.
- `unsat_contradiction`: an explicit unsatisfiable formula is not in SAT, using
  injectivity of the encoding.
- `Formula.maxVar`: the largest variable index occurring in a formula.
- `Formula.eval_eq_of_agree_on_vars`: evaluation only depends on assignments up
  to `maxVar`.
- `Formula.assign` and `Formula.sat_iff_bounded`: satisfiability of a formula is
  equivalent to satisfiability by an assignment over just its occurring
  variables.
- `Formula.assignments` and `Formula.mem_assignments`: a computable enumeration
  of all assignments on `Fin n`, with `Formula.assignments_length` counting
  them.
- `Formula.sat_iff_bounded_assignments`, `Formula.satSearch`, and
  `Formula.satSearch_eq_true`: a finite Boolean search procedure for
  satisfiability of a fixed formula.
- `Formula.assignOfWord` and its `ofFn`/length lemmas: read a bounded assignment
  from a Boolean certificate word.
- `Formula.maxVar_lt_encode_length`, `Formula.bounded_assignment_mem_SAT`, and
  `Formula.bounded_assignment_length_le`: bounded certificates fit inside a
  polynomial length bound.
- `encodeNat_injective` and `encodeNat_append_cancel`: injectivity and unique
  splitting of the unary-encoded variable indices used by `Formula.encode`.
- `Formula.encode_append_cancel_aux` and `Formula.encode_injective`: formula
  encodings are injective and uniquely split, proved by strong induction on
  total encoded length.
- `Formula.parseNat`, `Formula.parseFuel`, `Formula.parse`,
  `Formula.parseNat_encodeNat`, `Formula.parseFuel_encode`, and
  `Formula.parse_encode`: a computable prefix parser for formula encodings,
  with correctness on `f.encode ++ w`.
- `Formula.parseNat_spec`, `Formula.parseFuel_spec`, `Formula.parse_spec`, and
  `Formula.parse_eq_iff`: the converse parser theorem, so a successful parse
  exactly identifies `f.encode ++ w`.
- `find?_eq_some_of_mem_of_unique` and `find?_pred_of_eq_some`: generic list
  search lemmas used to reason about a finite decoder.
- `Formula.decode`, `Formula.decode_encode`, `Formula.decode_spec`,
  `Formula.decode_eq_iff`, and `Formula.decode_eq_none_iff`: a classical decoder
  for formula encodings.
- `Formula.enum` and `Formula.mem_enum_of_encode_length_le`: a computable finite
  enumeration of formulas up to a given encoding length.
- `Formula.decodeComp`, `Formula.decodeComp_encode`, `Formula.decodeComp_spec`,
  and `Formula.decodeComp_eq_decode`: a computable decoder obtained by searching
  that enumeration and agreeing with the classical decoder.
- `SAT_formula_unique`: the formula witnessing a SAT word is unique.
- `SAT_iff_decode_sat`: SAT membership restated using the classical decoder.
- `SAT_iff_bounded_witness`: SAT membership is equivalent to a bounded
  assignment for the witnessing formula.
- `SAT_bounded_certificate`: every SAT instance has a satisfying certificate
  whose length is at most the input length.
- `SATVerify`, `SATVerify_eq_true_iff`, `SATVerify_sound`, and
  `SATVerify_complete`: a concrete Boolean certificate checker for SAT, with
  soundness and existence of polynomially bounded accepting certificates.  It
  is still not compiled into the concrete TM model.
- `SATVerifyParsed`, `SATVerifyParsed_sound`,
  `SATVerifyParsed_eq_SATVerify`, and `SATVerifyParsed_complete`: a checked
  verifier that rejects malformed instance words by requiring a complete
  formula parse before running the SAT certificate check.
- `SATVerifierTMExists`: the remaining concrete verifier obligation, requiring
  a TM that computes `SATVerify` on input `x ++ cert`.
- `SATVerifierTMExists_implies_SATVerifierExists`: the TM obligation implies
  the abstract `SATVerifierExists` (`SAT ∈ NP`).
- `SATVerifierExists`: the Cook–Levin obligation (`SAT ∈ NP`) in the concrete
  TM model, isolated as an explicit hypothesis.
- `SATNotInPPoly`: the concrete lower bound `SAT ∉ P/poly`.
- `SATNotInPPoly_implies_not_PEqualsNP`: from the verifier hypothesis and
  `SATNotInPPoly`, derive `P ≠ NP`.
- `PPolyClosedUnderReductions`: the closure statement; proved by
  `pPolyClosedUnderReductions` in section 9.
- `SATNPComplete`: Cook–Levin packaged as `NPComplete SAT`.
- `NPNotInPPoly_iff_SATNotInPPoly`: assuming SAT NP-completeness, the abstract
  and concrete lower bounds are equivalent (closure is now discharged).
- `SATNPComplete_and_not_PPoly_implies_not_PEqualsNP`: the final concrete route.
- `not_PEqualsNP_of_DTM_obligations`: the same conclusion, packaging the DTM
  bridge and DTM reduction subroutines into the semantic reduction hypothesis.

## Section 12: polynomial-size Tseitin translation

The direct `Formula.ofCircuit` bridge is exact but tree-like.  Section 12 adds a
sharing-aware Tseitin translation:

- A computable duplicate-free enumeration `Circuit.nodesList`, proved equivalent
  to the finite set `Circuit.nodes`, gives every distinct circuit node a stable
  fresh variable `auxVar c n = auxOffset c + auxIndex c n`.
- `tseitinConstraint` locally forces the fresh variable of each node to agree
  with the node's Boolean value; `tseitinFormula` conjoins all constraints and
  the output literal.
- `tseitinAssignment` extends an input assignment by evaluating the node
  associated with each fresh variable.  `tseitinConstraint_eval_true` shows
  every local constraint is then satisfied.
- `tseitinFormula_mem_SAT_of_eval_true` and
  `eval_true_of_tseitinFormula_mem_SAT` prove the exact equivalence
  `circuit_tseitin_SAT_iff`: a circuit is satisfiable iff its Tseitin formula
  is in SAT.
- `formulaSize`, `formulaSize_andMany_le_of_bound`, and
  `encode_length_le_formulaSize` bound formula encodings.  With
  `tseitinConstraint_formulaSize_le`, `tseitinFormula_maxVar_le`, and
  `tseitin_encode_length_le`, the Tseitin encoding is polynomial in
  `c.size` and `c.maxVar`, unlike the tree expansion.
- `tseitinPoly` packages that blow-up as a `Polynomial ℕ` bound, proved by
  `tseitin_encode_length_le_poly`.
- `tseitinCertificate` turns a circuit-satisfying input into the corresponding
  bounded SAT assignment.  `tseitinCertificate_verifies` proves that this
  assignment is accepted by the formula checker, and
  `tseitinCertificate_length_le_poly` bounds its length by the same polynomial.

This supplies the semantic and size ingredients for Cook–Levin, but it does not
by itself discharge `SATVerifierTMExists`, `SATNPComplete`, or `SATNotInPPoly`.
Those remain explicit obligations; no lower bound or open result is assumed.

## Section 13: semantic Cook–Levin reduction

The Tseitin translation is now connected to an arbitrary NP verifier at the
circuit level:

- `timeBound_eval_monotone`, `run_add_eq`, `run_eq_of_halted_within`, and
  `acceptsIn_eq_of_halted_within`: monotonicity and stabilization lemmas for
  polynomial time bounds and halting runs.
- `Circuit.maxVar_orMany_le`, `Circuit.maxVar_ite_le`, `Circuit.const_maxVar_le`,
  `Circuit.vars`, `Circuit.mem_vars_le_maxVar`, and
  `Circuit.eval_eq_of_agree_on_vars_finset`: variable-bound and finite-variable
  machinery.  The `vars` formulation handles the zero-certificate case where
  `maxVar` alone is too coarse.
- `word_getD_take_eq_of_lt`: truncation preserves low-index input bits.
- `npInitBits` hardcodes `x` and leaves the certificate `y` as free input bits;
  `npInitBits_correct` proves it agrees with the bounded initial configuration
  whenever `y.length ≤ q.eval x.length`.
- `unrollBitsFrom` starts from an arbitrary bounded bit vector;
  `unrollBitsFrom_correct` proves correctness of the unrolled simulation.
- `npVerifierCircuit` is the resulting verifier circuit.  Its evaluation agrees
  with `acceptsIn V (x ++ y)` for all bounded certificates
  (`npVerifierCircuit_eval_eq_acceptsIn`).
- `SimBits.BoundedVars`, `SimBits.VarsBounded`, `stepBits_boundedVars`, and
  `stepBits_varsBounded` show the unrolling introduces no variables outside the
  certificate range; `npVerifierCircuit_vars_subset` packages this for the
  verifier circuit.
- `npReduction V p q x` is the Tseitin encoding of `npVerifierCircuit V p q x`.
  `npReduction_mem_SAT_iff` proves the exact satisfiability equivalence:
  `npReduction V p q x ∈ SAT` iff some certificate `y` of length at most
  `q.eval x.length` makes the verifier accept.  Truncation to the first
  `q.eval x.length` bits is justified by `Circuit.vars_subset` and
  `Circuit.eval_eq_of_agree_on_vars_finset`.
- `npInitBits_size_bound`, `unrollBitsFrom_size_bound`, and
  `npVerifierCircuit_size_bound` bound the circuit size of the unrolled verifier.
  `npTimePoly p q = p.comp (X + q)` is itself a polynomial, so
  `npCircuitPoly` and `npVerifierCircuit_size_le_poly` give a polynomial size
  bound in `|x|`.
- `maxVar_le_of_vars_subset` and `npReductionOutputPoly` give a polynomial bound
  on the Tseitin output length; `npReduction_length_le_poly` proves
  `|npReduction V p q x| ≤ (npReductionOutputPoly V p q).eval x.length`.
  Polynomial monotonicity is the already proved `timeBound_eval_monotone`.
- `npReductionFixedPoly`, `npReductionFixed`, and `npReductionFixed_length`
  turn the bounded-length reduction into a fixed-length one.  The Tseitin
  formula is conjoined with a fresh variable whose index absorbs the remaining
  slack, so the output length depends only on `|x|`.  This matches the fixed
  output length of `PolyTimeComputable` transducers.
- `Formula.and_var_sat_iff_of_fresh` and
  `npReductionFixed_mem_SAT_iff_accepts` prove that the padding preserves SAT
  membership and the NP acceptance equivalence.
- `NPSemanticReductionIsPolyTime` isolates the reduction-machine step: showing
  the explicit fixed-length word function `npReductionFixed V p q` is computed
  by a polynomial-time TM.  The length bound above makes the obligation
  coherent.  This is separate from `SATVerifierTMExists`, which supplies
  `SAT ∈ NP`.
- `PolyTimeComputableClosedUnderComposition` and
  `NPReductionSubroutineObligation` decompose that machine step in the concrete
  TM model.  In the composable `DTM` model, closure is a proved theorem, and
  `NPReductionDTMSubroutineObligation` asks only for the core encoder and
  assembler.  `DTMPolyTimeBridge` connects the two models, and
  `NPSemanticReductionIsPolyTime_of_DTM` shows that the bridge plus the DTM
  subroutines discharge the concrete reduction obligation.
- `semantic_cook_levin` proves `NPHard SAT` conditional only on that explicit
  machine-realization obligation; it does not assume Cook–Levin.
- `NP_subset_PPoly_of_reduction_and_SAT_in_PPoly` and
  `NPNotInPPoly_implies_SATNotInPPoly_of_reduction` show that the reduction alone
  transfers P/poly membership from SAT to all of NP, and contrapositively moves
  a lower bound from NP to SAT.  These do not need the SAT verifier obligation.

This closes the semantic gap in the 3b route.  The remaining obligations are:

1. `DTMPolyTimeBridge` and `NPReductionDTMSubroutineObligation`: translate the
   proved composable-model reduction into a concrete polynomial-time TM for
   `npReductionFixed`.
2. `SATVerifierTMExists`: a concrete polynomial-time TM for the SAT certificate
   checker on `x ++ cert`, including reliable parsing of the instance prefix.
3. `SATNotInPPoly`: the concrete circuit lower bound for SAT.

All three are explicit propositions, not axioms.  `not_PEqualsNP_of_obligations`
packages them into the final implication.

The file also records the P/poly consequence of an NP-complete language being
in P: `NPComplete_in_P_implies_NP_subset_PPoly` and its specialization
`SAT_in_P_implies_NP_subset_PPoly`.  These use the already proved circuit-level
closure `pPolyClosedUnderReductions`, so no separate machine-composition theorem
is needed for this direction.  In particular,
`SAT_in_P_implies_not_SATNotInPPoly` shows that SAT in P contradicts the
concrete lower-bound hypothesis.

Within the composable DTM reduction construction, the one-descriptor encoder,
all pure parser/length facts, and the unary arithmetic needed for padding are
now fully proved.  `unaryPred`, `dPolyTimeComputableClean_unaryPred`,
`unaryPredIter`, and `unaryPred5` compute truncated unary subtraction;
`unarySubInput` cleanly rewrites `encodeNat L ++ y` into two unary codes, and
`paddingCode_of_length` proves that composing it with `unarySub` and
`unaryPred5` yields the exact code `Formula.encodeNat ((L - y.length) - 5)`.
The transducer composition theorem packages this as
`dPolyTimeComputable_paddingCode`.  The same arithmetic is also available for
an explicit pair of unary codes through `dPolyTimeComputable_paddingFromHeader`
and `paddingFromHeader_encodeNat`.  `dropFirstUnary` is now also available as a
clean transducer, so unary fields can be stripped in same-input append
pipelines.  These results supply the arithmetic part of
the padding computation for `npReductionAssemblerDAG`; the assembler side is
now discharged by a direct transducer composition described below.  The
verifier-core transducer remains an explicit obligation rather than an axiom:

1. Iterate `nodeConstraintEncode` over `parseNodeDescSeq` to prove
   `DPolyTimeComputable nodeConstraintSeqEncode`, then add the final output
   variable to obtain `DPolyTimeComputable tseitinAssemble`.  Both steps are now
   discharged: `nodeConstraintSeqFold_DPolyTimeComputable`,
   `NodeConstraintSeqFoldComputable_established`,
   `NodeConstraintSeqEncodeComputable_established`,
   `tseitinAssembleFold_DPolyTimeComputable`,
   `TseitinAssembleFoldComputable_established`, and
   `TseitinAssembleComputable_established` are proved from the concrete emitter
   and its extension below.  The fold view `nodeConstraintSeqFold` makes the
   repeated prefix-and-append step explicit; `nodeConstraintSeqFold_eq` shows
   it is equivalent as a word function, and `NodeConstraintSeqFoldComputable`
   is interderivable with `NodeConstraintSeqEncodeComputable`.  Likewise
   `tseitinAssembleFold` exposes the final
   `[true, false] ++ constraints ++ [false, false] ++ code` arrangement, with
   `tseitinAssembleFold_eq` giving interderivability of
   `TseitinAssembleFoldComputable` and `TseitinAssembleComputable`.

A first concrete DTM step for the fold view is now present.
`DNodeDescSeqIndexTM` scans a well-formed `NodeDescSeq.encode ds ++ rest`
descriptor by descriptor: after `Drun_DNodeDescSeqIndexTM_start` it uses the
tag bits to select one of the unary-field skip loops, and
`Drun_index_desc` / `Drun_index_seq` prove that a whole descriptor or a whole
descriptor prefix is consumed without touching the output or work tape.  The
terminator `[true, true, false]` switches to a copy loop; `Drun_index_copy`,
`Drun_index_term`, and `Drun_index_terminator` show that the trailing field is
emitted as `firstUnaryCode rest`.  `NodeDescSeq.descriptorWord`,
`NodeDescSeq.descriptorLength`, `NodeDescSeq_encode_eq`,
`NodeDescSeq_encode_length`, and `NodeDescSeq_descriptorWord_length` separate
the descriptor bytes from the terminator for the final
`Drun_index_wellformed` lemma.  The scanner is now total: the productive-state
invariant proves that every transition after the boundary step advances the
input head, so `DNodeDescSeqIndexTM_halts` gives a `z.length + 2` step bound on
every input.  The generic `Drun_output_length_le` bounds output growth by one
bit per step, and `nodeDescSeqIndexOutput` packages the bounded output as a
proved `DPolyTimeComputable` function.  Since the same machine never hands off
and never writes or moves on the work tape,
`dPolyTimeComputableClean_nodeDescSeqIndexOutput` also packages it as a
`DPolyTimeComputableClean` witness, so fixed words may be prepended with
`dPolyTimeComputableClean_nodeDescSeqIndexOutput_prepend` without losing the
clean invariants.  On well-formed encoded descriptor
sequences, `nodeDescSeqIndexOutput_encode` identifies that output with
`firstUnaryCode rest`, matching the index value needed by
`nodeConstraintSeqFold`.  For the assembler side,
`tseitinIndexSuffixOutput` prepends the encoded-variable tag to that scanned
index; it has a proved clean transducer and
`tseitinIndexSuffixOutput_encode` identifies its value on encoded descriptor
sequences with `[false, false] ++ Formula.encodeNat i`.  This supplies the
variable-suffix half of `tseitinAssembleFold`.  Together these supply the
scanned-index half of `nodeConstraintSeqFold`.  For the other half, a concrete
243-state controller `seqEmitTM5` in namespace `PNPSeqEmit5` is now the
current emitter.  It dispatches on descriptor tags, emits the exact constant
bit prefixes, stores repeated unary fields on the work tape, and rewinds them
with explicit states; it does not reset the input head.  The work tape starts
with sentinels at positions `0` and `1`, stores each field as
`true^(n+1) false`, and uses the `EmitState.clear` handoff so malformed inputs
end with an empty final output.  The branch lemmas `run_desc_constFalse_pre`,
`run_desc_constTrue_pre`, `run_desc_var_pre`, `run_desc_not_pre`,
`run_desc_and_pre`, and `run_desc_or_pre` verify the productive paths;
`run_bad_constFalse`, `run_bad_constTrue`, `run_bad_var`, `run_bad_not`,
`run_bad_and`, `run_bad_or`, and the `run_dispatch_none_*` lemmas cover
malformed and short inputs.  `run_descSeq_pre`, `run_seq_parse_aux`,
`seqEmitParseFromFuel_spec`, and `seqEmitParse_eq_nodeConstraintSeqFold`
identify the emitted fold output and give the explicit bound
`t ≤ 1000 * ((n + 1) * (n + 1))`.  Finally `seqEmitTM5_run_bound`,
`nodeConstraintSeqFold_DPolyTimeComputable`, and
`seqEmitTM5_realizes_nodeConstraintSeqFold` discharge total halting, exact
output, and the polynomial output-length bound without assumptions.  The older
reset-based controller remains in the file as historical machinery but is not
used for this realization.

The emitter is then extended in namespace `TseitinAssembleImpl` to
`tseitinAssembleTM`, a 249-state transducer that first emits the leading
`[true, false]`, runs `seqEmitTM5` through the descriptor sequence, replaces the
old terminator step with `[false, false, false]`, copies the final unary index
after that separator, and clears the output when that suffix has no terminating
`false`.  The lift lemmas `Dstep_tseitinAssembleTM_lift` and
`Drun_tseitinAssembleTM_lift` propagate the emitter run before its last
terminator, while the `idxFF0`/`idxFF1`/`idxScan`/`idxEnd` one-step and unary-copy
lemmas verify the appended suffix.  `run_seq_parse_aux_before_last` isolates
the emitter state just before its last terminator bit;
`tseitinAssembleTM_run_bound` proves total halting and exact output for
`tseitinAssembleFold` with the explicit polynomial bound
`10 + n + 1000 * ((n + 1) * (n + 1))`.  Together with
`Drun_output_length_le`, this gives
`tseitinAssembleFold_DPolyTimeComputable`,
`TseitinAssembleFoldComputable_established`, and
`TseitinAssembleComputable_established`.  No lower bound is assumed here.

The assembly transducer is now complete.  `dagAuxTM` scans the leading unary
target length, delegates the descriptor suffix to `tseitinAssembleTM` through
lifted emitter states, and leaves the original input available to the emitter;
`dagAuxTM_run_bound`, `dagAuxOutput`, and
`dPolyTimeComputable_dagAuxOutput` give total halting and exact output.  The
separate `paddingTM` transducer consumes `Formula.encodeNat L ++ f` and emits
`[true, false] ++ f ++ [false, false] ++ Formula.encodeNat (L - f.length - 5)`,
with explicit cases for short input, insufficient padding, and `f.length > L`.
Its total bound is `20 * |x| + 100`, output bound is `2 * |x| + 20`, and
`paddingFunction` is proved `DPolyTimeComputable`.  Finally
`paddingFunction_dagAux` identifies `paddingFunction (dagAuxOutput z)` with
`npReductionAssemblerDAG V p q z` on every input, so composition gives
`dPolyTimeComputable_npReductionAssemblerDAG V p q`.  The quantified second
conjunct of `DAGReductionSubroutinesComputable` is packaged as
`npReductionAssemblerDAGComputable`.

2. Build the verifier-circuit enumeration transducer so that
   `npReductionCoreDAG V p q` is polynomial-time computable.  The assembly half
   is now discharged by `npReductionAssemblerDAGComputable`; the verifier-core
   half remains.  It splits cleanly into a unary target-length prefix and the
   Tseitin descriptor sequence, and
   `dPolyTimeComputable_npReductionCoreDAG_of_clean_parts` proves the whole core
   computable once clean witnesses for those two parts are supplied.  Their
   conjunction is named `DAGReductionSubroutinesComputable`; it instantiates
   `NPReductionDTMSubroutineObligation_of_dag_computable`.  The arithmetic side
   now has its first concrete primitive: `DUnaryAddTM` scans two consecutive
   unary codes and `dPolyTimeComputable_unaryAddCode` proves the corresponding
   polynomial-time transducer, with `unaryAddFirst_encodeNat` identifying its
   output on valid pairs with `encodeNat (a+b)`.  Composing it with the length
   transducer gives `dPolyTimeComputable_unary_length_add_const c`, the first
   nontrivial step toward a transducer for `npReductionFixedPoly`.

   The same
   arithmetic layer now includes a full unary multiplication transducer:
   `DUnaryMulTM` copies the second operand to its work tape and emits one copy
   of the first operand per marker, `unaryMulFirst_encodeNat` identifies its
   output on valid pairs with `encodeNat (b*a)`, and
   `dPolyTimeComputable_unaryMulFirst` packages the construction with a cubic
   polynomial bound.  This supplies the second basic operation needed for a
   Horner-style evaluation transducer for `npReductionFixedPoly`.

   The append discipline for the two core parts is now stronger than before.
   `DPolyTimeComputableFB` records a no-handoff machine that halts with blank
   work and `workHead = 0`; `DPolyTimeComputableClean.toFB` converts every
   clean transducer to this form, and `DPolyTimeComputableFBAppend` reruns both
   stages from the original input with an output prefix.  The prefix-preserving
   multiplier `DUnaryMulKeepFirstTM` was rebuilt with a reverse work pass: its
   functional specification `unaryMulKeepF` is proved
   `DPolyTimeComputableFB` by `dPolyTimeComputableFB_unaryMulKeepF`.  This is
   the current base for chaining arithmetic without a global `DTM` change.
   A separate no-handoff length transducer `DLength2TM` is also proved FB by
   `dPolyTimeComputableFB_unary_length`; unlike the older `DUnaryLengthTM`, it
   never changes the input word, so it can be used as the first stage of an FB
   append without losing the original input.

A parallel header-format decomposition is also available.  `npReductionCoreHeader`
emits the target length, the exact Tseitin-encoding length, and the Tseitin
formula itself; `npReductionAssemblerHeader_core` proves that
`npReductionAssemblerHeader` rebuilds `npReductionFixed` from that format.
`npReductionCoreHeader_length_le_poly` records the polynomial size bound, and
`NPReductionDTMSubroutineObligation_of_header_computable` packages the remaining
header-transducer obligation.  This format isolates the arithmetic proved by
`dPolyTimeComputable_paddingFromHeader`, but the header assembler itself is not
yet a proved transducer.

A second header format moves the padding arithmetic into the core.
`npReductionCorePadded` emits `encodeNat k ++ f.encode`, where `k` is exactly the
fresh-variable index used by `npReductionFixed`.  The corresponding assembler
only concatenates a constant prefix, the formula field, a constant separator,
and the unary padding field; `dPolyTimeComputableClean_npReductionAssemblerPadded`
proves that this assembler is a clean polynomial-time transducer, and the
quantified second conjunct is packaged as
`npReductionAssemblerPaddedComputable`.
`npReductionPadded_mem_SAT_iff_accepts` transfers the SAT/NP semantic correctness
through the assembly step.  The core
remains an explicit computability obligation, but the end-to-end assembler no
longer needs to recompute subtraction while preserving the original input.
`PaddedHeaderReductionSubroutinesComputable` and
`NPReductionDTMSubroutineObligation_of_paddedHeader_computable` package this
route.  The packaged consequences include
`SATNPComplete_of_paddedHeader_obligations`,
`NP_subset_PPoly_of_paddedHeader_obligations`, and
`NPNotInPPoly_implies_SATNotInPPoly_of_paddedHeader_obligations`.

`not_PEqualsNP_of_dag_obligations` packages the entire route: once the remaining
DAG verifier-core transducer, the DTM/TM bridge, the SAT verifier realization,
and the concrete lower bound are supplied, the conclusion `¬ PEqualsNP`
follows.  These remain construction gaps, not axioms; the corresponding `Prop`s
are uninstantiated in the canonical file.  The DAG assembly transducer itself
is no longer a gap: `dPolyTimeComputable_npReductionAssemblerDAG` is proved.

Mathlib's `Computability/TuringMachine` files do contain a constructive chain
from `Computable`/`Partrec` functions to TM2 and then TM1/TM0 machines, but the
pinned library has no theorem promoting that simulation to polynomial time and
even states composition of polynomial-time TM2 computers as `proof_wanted`.
For that reason the concrete `TM`/`PolyTimeComputable` model here remains the
right place to discharge the Cook–Levin machine obligations explicitly.

## Direct SAT verifier route: found obstruction

The semantic split lemma `SATDirect.SATVerify_iff_parse_combined` was added:
`SATVerify x cert = true` is equivalent to prefix-parsing the combined word
`x ++ cert`, provided the parsed suffix is literally the original `cert` and
has length `maxVar + 1`.  However, the strong machine obligation
`SATVerifierTMExists` is **impossible as currently stated**.  A verifier sees
only the concatenated word `x ++ cert`, so it cannot distinguish different
splits of the same word.  The formal counterexample is
`z = (Formula.var 0).encode ++ [true]`: it is accepted for the split
`(Formula.var 0).encode, [true]`, but the same word with the split
`[], z` has `SATVerify [] z = false`.  The theorem
`not_SATVerifierTMExists` proves this contradiction using the defining
correctness clause of any putative machine.

Consequently, every downstream theorem that assumes `SATVerifierTMExists` is
vacuous until the pair encoding is repaired.  A repaired encoding has now been
added: `pairCode x y = code(x) ++ [false,true] ++ y`, where each instance bit is
doubled (`false ↦ 00`, `true ↦ 11`), is injective
(`PairCode.pairCode_injective2`), and has a left inverse on encoded pairs
(`PairCode.decode_pairCode`).  `InNPPair` and `SATVerifierPairTMExists`
restate the verifier obligations using this input format, and the easy
packaging theorem `SATVerifierPairTMExists_implies_InNPPair_SAT` is proved.

The surrounding P/NP infrastructure now has a parallel pair-coded layer:
`NPPairClass`, `PEqualsNPPair`, `PairProjectionBridge`,
`inP_subset_inNPPair`, `PEqualsNPPair_iff_inclusion`, and the concrete route
`SATVerifierPairTMExists_implies_not_PEqualsNPPair`.  The projection bridge is
no longer a new hypothesis: `DProjectTM` projects `pairCode x y` to `x` in
polynomial time, and `PairProjectionBridge_of_obligations` derives the
base-`TM` bridge from the already-standing `DTMPolyTimeBridge` and
`ClosedPUnderReductions` hypotheses.  Consequently
`SATVerifierPairTMExists_implies_not_PEqualsNPPair_of_obligations` gives the
final contradiction from a repaired SAT verifier plus the two older machine
obligations and `SATNotInPPoly`.

The concrete verifier work is now isolated at the transducer level by
`SATVerifierPairDTMExists`: it asks for a polynomial-time DTM computing a word
which, on `pairCode x cert`, is `[true]` exactly when `SATVerify x cert` is
true.  `SATVerifierPairDTMExists_implies_SATVerifierPairTMExists` transfers
this to the concrete base-`TM` verifier using `DTMPolyTimeBridge` and
`ClosedPUnderReductions`, and
`SATVerifierPairDTMExists_implies_not_PEqualsNPPair_of_obligations` completes
the contradiction route with `SATNotInPPoly`.  The first two pieces of the
concrete transducer are now proved: `dPolyTimeComputable_pairProject` and
`dPolyTimeComputable_pairSecond` recover the two components of `pairCode` with
explicit finite-state transducers.  The certificate-length check has also been
removed from the remaining obligation: `SATVerifyLoose` reads the assignment as
a total `getD` function, is sound and complete for `SAT`.  The fixed-index
lookup subroutine `dPolyTimeComputable_getD` is now proved for the transducer
model, and `SATVerifierPairLooseDTMExists` isolates only the remaining
decoded-formula evaluation bit.  The corresponding transfer theorems put `SAT`
in `InNPPair` and complete
the contradiction with `SATNotInPPoly`.  The two older bridge obligations still
remain to be discharged.  Vendoring the external Cook--Levin development does
not remove this obstruction: its verifier relation also depends on an explicit
pair encoding, whereas the legacy obligations here concatenate bare words.

A pure-data layer for the concrete evaluator is now in place.  `Formula.decorate`
prefixes each formula node by its evaluated value, `Formula.checkTraceAux`
checks the local gate equations and accumulates variable assignments, and
`Formula.parseTraceFuel` recovers the underlying formula shape by ignoring the
value bits.  The proved lemmas `checkTraceAux_decorate_partial`,
`checkTraceAux_decorate_none`, `parseTraceFuel_decorate`, and
`trace_certificate_complete` give both completeness of decorated certificates
and a structurally parsed formula.  The derived lemma
`trace_certificate_of_sat` packages this for `SAT`: every satisfiable encoded
formula has a decorated certificate whose parsed formula is the original and
whose checked root value is `true`.  The exact soundness direction is also now
proved: `parseTraceFuel_result_tag` and `parseTraceFuel_consumes` characterize the
tag bits and fuel consumption of a successful parse, and
`checkTraceAux_sound_aux` carries a concrete assignment through the recursive
checker.  The packaged lemma `checkTraceAux_sound` shows that if the checker
accepts a parsed trace with root value `true`, then the parsed formula is
satisfiable.  This completes the data-level acceptance equivalence for decorated
traces.  The predicate `SATVerifyTrace` packages those checks: it decodes `x`,
parses the certificate, requires the parsed formula to match, and returns the
checked root value.  `SATVerifyTrace_sound` and `SATVerifyTrace_complete` show
that this predicate decides membership in `SAT`, with certificates bounded by
`2 * x.length`; `trace_certificate_of_sat_bounded` supplies the required witness.
The corresponding base-TM and transducer obligations are isolated as
`SATVerifierPairTraceTMExists` and `SATVerifierPairTraceDTMExists`, with transfer
theorems to `InNPPair SAT` and `¬ PEqualsNPPair`.  The polynomial-time DTM that
performs these checks on `pairCode x cert` has not yet been constructed, so
both DTM obligations remain explicit.  The original-route connection is also
packaged: `PairTraceVerifierToBareBridge` isolates the machine-level conversion
from the pair-coded trace verifier to the bare-concatenation verifier, and
`not_PEqualsNP_of_pairTrace_obligations` combines that bridge with the trace DTM
obligation and `SATNotInPPoly` to prove `¬ PEqualsNP`.

A single-pass version of the trace checker is now promoted as well.
`Formula.checkTraceAgainstFuel` walks the encoded formula and the decorated
certificate together, so it avoids the separate parse/check passes used by
`SATVerifyTrace`.  `checkTraceAgainstFuel_spec` relates a successful run to the
structural parser and checker, and `checkTraceAgainstFuel_decorate` supplies the
certificate-completeness direction.  The wrapper `SATVerifyDirect` accepts a
decorated certificate with empty residual words, with proved soundness and a
bounded completeness witness.  The corresponding obligations are packaged as
`SATVerifierPairDirectTMExists` and `SATVerifierPairDirectDTMExists`, with
transfer theorems to `InNPPair SAT`, `¬ PEqualsNPPair`, and, via
`PairDirectVerifierToBareBridge`, the original `¬ PEqualsNP`.  The remaining
machine construction is isolated as `SATDirectPairTransducerComputable`, i.e.
`DPolyTimeComputable satVerifyDirectPairFun`; the proved lemma
`SATDirectPairTransducerComputable_implies_SATVerifierPairDirectDTMExists`
shows that this single transducer obligation discharges the direct DTM
verifier, and `not_PEqualsNP_of_directTransducer` packages the original
`¬ PEqualsNP` conclusion through that single obligation together with the
existing bridge/closure hypotheses.  This is the pure-data core intended for
the still-open concrete polynomial-time verifier construction; it does not by
itself remove the DTM obligation.

For the original (bare-concatenation) class equality, the direct route is already
formalized by `SATNotInPPoly_implies_not_PEqualsNP`: it applies the existing
`NPNotInPPoly_implies_not_PEqualsNP` theorem to `⟨SAT, SATVerifierExists,
SATNotInPPoly⟩`.  Thus the remaining concrete work can be aimed either at the
parsed bare verifier required by `SATVerifierExists` or at the pair-coded
transducer layer above.

The question itself is *stated*, not proved or refuted — as expected for an
open problem.

## Check

```sh
export PATH="$HOME/.elan/bin:$PATH"
cd pnp-mathlib
lake env lean PNP.lean
```

To check the top-level copy from the same project:

```sh
lake env lean ../PNP.lean
```

On a fresh checkout you first need to fetch/build the pinned mathlib dependency:

```sh
lake update
lake build Mathlib.Algebra.Polynomial.Eval.Defs
```

There should be no errors; the pinned build emits only non-fatal linter
warnings from the long constructive proofs.
