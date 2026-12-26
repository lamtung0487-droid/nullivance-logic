# Foundations of Nullivance
## From Two Evidence Channels to State-Changing Measurements

Trinh Tung Lam · Monograph R3 · English edition · 26 December 2026

An instrument reads zero. The reading may be exact. Does it tell us why the signal is zero? If the next experiment changes the specimen, what should we measure first to answer a question about the original specimen?

## Abstract

We distinguish evidence for and against a proposition, the structure that generates it, and the record available to an observer. Thresholding reduces propositional evaluation to four values. Even complete recovery of both real-valued channels need not determine the hidden structure.

Our target Q requires zero intensity and non-neutral structure on both sides. Given exact measurements on copies, it suffices to recover the intensities and distinguish neutrality on each side. On a single specimen the first measurement can erase the very distinction we seek.

For amplification with gate switching, recognition is possible exactly when there are two readout times at which the signal gap exceeds twice the observation error bound. For simultaneous mixing we give two bounds. At one parameter setting four rounds are necessary and sufficient to decide Q, yet no finite budget suffices both to decide Q and to preserve all original distinctions.

> Answering a question, keeping specimens distinguishable and reconstructing the original specimen are three different tasks.

## Reading guide

~02–09   Propositional logic, four signs and proof theory
~10–22   Observation, interventions on copies and error
~23–29   Data records, quantifiers and related work
~30–38   Single-specimen dynamics, limitations and conclusions
~39–47   Research map, Lean indices and references

Vietnamese original, Lean sources and checks · DOI 10.5281/zenodo.25647540 | https://doi.org/10.5281/zenodo.25647540

---

# 01   Why start with zero?

Imagine two rooms behind a wall. In room A nobody is sending a message. In room B a message has been prepared but not transmitted. A receiver registers intensity zero in both cases. Assigning the same number to the two observations is entirely correct. Inferring that the rooms are alike is a further step that requires justification.

The rooms merely motivate a question. We do not assume that a physical device implements the measurements below. We need a language in which to exhibit two states, specify the observation that identifies them and prove what follows from that identification.

## Three questions we can test

Write α for intensity and Θ for structure. Zero intensity need not determine the accompanying structure. Instead of treating this intuition as a law of nature, we ask three questions within an explicit model.

| Motivation | Mathematical question |
| Meaning and distinction | Which states does an observation identify? Can the target property differ between them? |
| Truth and manifestation | If we reduce two magnitudes to bits before evaluation, do we get the same result as evaluating first and projecting afterwards? |
| Structure at α = 0 | Can two states have the same manifestation while only one satisfies a specified structural condition? |

## An initial limitation

Allowing Θ to remain in a data type when α = 0 is a modelling decision. It does not establish the existence of a hidden physical entity, much less its causal influence. To demonstrate an effect in the model, we must specify a transformation and show that the two states yield different observations after it.

:Numbers in brackets link to references on pp. 44–45 and 47. Codes L and M link to Lean declarations on pp. 41–43 and 46. Appendix B explains how to check them.

---

# 02   From evidence to inference

The operator ⊕ retains evidence common to two inputs. A separate question is whether our proof rules yield exactly the conclusions forced by every valuation. Threshold projection connects the two questions by turning an operation on real numbers into a test on two bits.

@chain
## Three kinds of object

**Generating state s.** A hypothesis about the source of evidence. Each atom has two sides, each with an intensity and a structure. The first arrow requires a specified map; a truth table alone does not supply it.

**Valuation v.** Assign v(p) = (t,f) to each atom p. These pairs determine every propositional formula. Two generating models that yield the same valuation cannot disagree on a core formula. The core also accepts v directly, without any generating layer.

**Answer at a threshold.** For a chosen τ, ask whether each side reaches τ. The binary answers give one value in FOUR. We may then ask about a particular sign, but a single sign does not generally determine the pair.

## Why prove results over the reals?

Testing a grid does not settle what happens at the threshold or between grid points. Our proofs use identities and induction. In the hidden property below, α = 0 is an exact equality. A near-zero reading may merely narrow the feasible set.

:The arrows indicate the direction of evaluation. To reverse them, specify what data remain and which property is to be recovered. See §§09–13.

---

# 03   Two channels, four signs, four values

A valuation v assigns each of the countably many atoms p₀, p₁, … a pair of real numbers in [0,1]². The coordinate t measures support and f measures opposition. By independent channels we mean that neither f = 1 − t nor any other constraint restricts the square. We assume no probabilistic independence.

> T⁺ : t ≥ τ       T⁻ : t < τ       F⁺ : f ≥ τ       F⁻ : f < τ

Signs are metalinguistic tests, not four connectives. We take 0 < τ ≤ 1 and count equality as reaching the threshold. Write hτ(x) = 1 if x ≥ τ and 0 otherwise. Projection sends (t,f) to πτ(t,f) = (hτ(t), hτ(f)).

@quadrants
## Why not make the channels complementary?

If f = 1 − t, then B requires 2τ ≤ 1, whereas N requires 1 < 2τ. No single threshold allows both values on the complementary line. The qualification matters: at τ = 0.5 the point (0.5, 0.5) still gives B. Complementarity does not eliminate both values at every threshold.

At threshold 0.5 the unrestricted pairs (0.8, 0.7) and (0.2, 0.3) give B and N respectively. A single support flag merges T with B and F with N. This is safe only if we no longer need the opposition bit.

:L01–L03, L60. The inequalities in L60 rule out a complementary representation with these tests, not every encoding by one number.

---

# 04   Two senses of “and”

Formulas are finite trees built from atoms using ¬, ∧, ∨ and ⊕. There are no truth constants. Material implication p ⇒ q abbreviates ¬p ∨ q. For x = (t,f) and y = (u,w), evaluate each node as follows.

| Operation | Support | Opposition | Interpretation |
| ¬x | f | t | Exchange the channels |
| x ∧ y | min(t,u) | max(f,w) | One strong objection suffices |
| x ∨ y | max(t,u) | min(f,w) | Both must face opposition |
| x ⊕ y | min(t,u) | min(f,w) | Retain what each channel shares |

## Two orders give two meets

In the truth order, x lies below y when t ≤ u and f ≥ w. Increasing support or decreasing opposition moves upwards. The greatest lower bound is ∧. In the information order, x lies below y when t ≤ u and f ≤ w. Here the greatest lower bound is ⊕. More information can mean more evidence on both sides, including stronger opposition.

Take x = (0.8, 0.7) and y = (0.2, 0.3). Both x ∧ y and x ⊕ y have support 0.2. Their opposition levels are 0.7 and 0.3 respectively. Negate the expressions and test T⁺ at 0.5 to tell them apart. Agreement on outermost support alone does not justify substitution in arbitrary contexts.

## Is the extra connective necessary?

On inputs T and F, every expression built solely from ¬, ∧ and ∨ still gives T or F. Yet T ⊕ F = N. Consensus is therefore undefinable by the other operations if equality of both coordinates is required. This is an expressiveness result for the chosen language, not a claim to have invented the information meet. For support alone, see §07a.

:L01, L11, L14–L17. The Nullivance symbol ⊕ denotes the operation often written ⊗ in the bilattice literature [2, 3].

---

# 05   Evaluate first or project first?

The values 0.51 and 0.99 differ considerably, yet both reach 0.5. If we replace each value by a bit before evaluating a long formula, can the discarded differences affect the final answer?

## Theorem 1 · Exact projection

For every propositional formula φ, valuation v and admissible threshold τ, evaluating over the reals and then projecting gives the same result as first projecting the atoms and then evaluating in FOUR. Write E and E₄ for the two evaluations:

> πτ(E(v,φ)) = E₄(πτ ∘ v, φ).

**Proof.** The atomic case is immediate. For negation, swapping coordinates before or after the test gives the same pair. The smaller of two numbers reaches the threshold exactly when both do. The larger reaches it exactly when at least one does. Thus hτ preserves min and max. Apply these identities coordinate by coordinate to the three binary connectives and induct on the formula tree. Equality of the bit pairs gives equivalence for each sign.

## Why is consequence independent of the threshold?

For finite Γ, signed consequence Γ ⊨ sφ requires every valuation satisfying all the signs in Γ to satisfy sφ at every admissible threshold, with premises and conclusion tested at the same threshold. Fix any such τ. The theorem converts a real countermodel into a FOUR countermodel. Conversely, read each bit as the real number 0 or 1. Since 0 < τ ≤ 1, projection returns the original bits. Hence the consequence relation over all valuations is the same at every admissible threshold.

An individual valuation need not give an invariant answer. The value 0.6 reaches 0.5 but not 0.7. At τ = 0 the projection identity still holds, but the entire square maps to B and the reconstruction of all four values fails.

:L02–L03, L05–L07. This identity concerns the language of §04. It does not automatically extend to sums, averages or infinite quantifiers.

---

# 06   Which contradictions close a branch?

Let p mean “the door is open” and q mean “the light is on”. Give p the value B and q the value N. Then T⁺p and T⁺¬p both hold but T⁺q fails. Disagreement about the door does not settle the light. This is a countermodel to explosion, not a rule for deciding which source to trust.

## A proof by hand

From T⁺(p ∨ q) and T⁻p derive T⁺q. Add the opposite sign of the conclusion, T⁻q. Since support for a disjunction is a maximum, satisfying the branch requires T⁺p or T⁺q.

@tree
Replace T⁻p by F⁺p and the left branch stays open. The countermodel B,N above satisfies T⁺(p ∨ q), F⁺p and T⁻q. A lack of support cannot simply be replaced by the presence of opposition. In the same countermodel p and p ⇒ q reach the support threshold but q does not.

## Scope of completeness

On finite branches, each decomposition rule leaves at least one satisfiable successor if its input is satisfiable. Conversely, on a fully decomposed open branch without opposite signs, assign the two bits of each atom independently to meet the remaining demands. This is the idea behind soundness and completeness. Enumerating at most 4^n valuations for n atoms also gives a decision procedure, not an optimal bound for all algorithms.

Infinite premises pose a different problem. Propositional compactness gives a finite subset sufficient for a valid consequence. It does not tell us how to read an arbitrarily specified infinite set.

:L05–L09. The tree is an illustration. Equivalence of two inductively defined closure relations does not itself produce an externally checkable proof file.

---

# 07   When the two sides agree

An early question was whether contradiction could lead back to a state with no manifestation. Combining evidence levels and observing their generating state are different operations. A connective in a language does not by itself change the world.

## Proposition 2 · Consensus with negation

If E(v,φ) = (t,f) and m = min(t,f), then

> E(v, φ ⊕ ¬φ) = (m,m). For m < τ we get N; for m ≥ τ we get B.

Simply combine (t,f) with (f,t) and take the minimum on each side. At τ = 0.5 the following cases show why consensus does not dissolve every conflict.

| Value of φ | Value of ¬φ | Consensus | Projection |
| (0.9, 0.2) | (0.2, 0.9) | (0.2, 0.2) | N |
| (0.9, 0.7) | (0.7, 0.9) | (0.7, 0.7) | B |

If φ and ¬φ both reach the support threshold, then m ≥ τ. In that case consensus cannot give N at the same threshold. Nor does N in the first row establish zero hidden intensity. Equality, falling below a threshold and being zero are distinct properties.

## Why revisit natural deduction?

The expressions ¬(p ⊕ q) and ¬p ⊕ ¬q agree. The original ND rules, however, adequately constrain only the support channel of ⊕. Interpreting ⊕ as ∧ still validates the old rules, but the transformation fails for p = T and q = F. Thus the original ND misses a valid consequence. The strengthened NDO has a separate completeness result for support consequence. The signed tableau is distinct from both.

:L04, L12–L13. The equality (m,m) is algebraic. It establishes no hidden structure behind consensus.

---

# 07a   What does it mean to eliminate a connective?

Two similar problems impose different standards. The first asks for a replacement formula with the same pair of values on every input. The second asks only for mutual derivability of the formula and its replacement in the support calculus NDO.

| Requirement | Consequence for ⊕ |
| Preserve the FOUR pair | Impossible. The inputs T and F in §04 are a counterexample. |
| Mutual derivability in NDO | Possible. Every φ has an equivalent formula truthCore(φ) free of ⊕ in this sense. |

## A context-sensitive translation

Let P(φ) represent support for φ and M(φ) support for ¬φ. Start with P(p) = p and M(p) = ¬p. At negation, interchange P and M. At a binary node, combine the two translations in each column using the indicated operation.

| Node | Column P | Column M |
| Conjunction ∧ | ∧ | ∨ |
| Disjunction ∨ | ∨ | ∧ |
| Consensus ⊕ | ∧ | ∧ |

Consider ¬(p ⊕ q). The translation gives ¬p ∧ ¬q. Simply replacing ⊕ by ∧ under the negation would give ¬(p ∧ q). With p = T and q = F, the correct translation has support 0 and the direct substitution has support 1.

**Proof.** Induct simultaneously on the tree. Double negation handles the exchange of columns; De Morgan rules handle the two columns of conjunction and disjunction. For ⊕ in column M we need both directions of the NDO De Morgan rule. Introduction and elimination then give mutual derivability with the corresponding conjunction for support. This does not license arbitrary substitution under every connective.

:L11–L13, L61–L62. See also Metatheory.truthCoreNeg and NDO.to_truthCoreNeg in [20]. Mutual derivability here does not entail equality of the full pair.

---

# 08   The α/Θ generating model

The logic of §03 does not require an account of where t and f come from. To investigate structure in the absence of a signal, we add a model of the source. A frame G has integer dimension d ≥ 1. Each side consists of intensity α in [0,1] and structure Θ in [0,1]^d.

## A replaceable interface

A stability function Φ maps structures into [0,1]. The frame requires Φ(1 − Θ) = Φ(Θ) and Φ(η) = 1, where every component of η is 1/2. The effective intensity of a side is αΦ(Θ). A two-sided state therefore gives the initial observation

> init(s) = ( α₊ Φ(Θ₊),  α₋ Φ(Θ₋) ).

These are conditions on a mathematical structure, not new axioms about all physical objects. In one dimension the standard choice is Φ(θ) = 1 − 2|θ − 1/2|. In d dimensions the standard frame takes the geometric mean of d component values. A single extreme coordinate, 0 or 1, makes the standard product vanish. This last fact need not hold in every admissible frame.

## Does the generating layer restrict the logic?

Given any (t,f) in the square, take both structures neutral and choose intensities t and f respectively. Then init returns exactly (t,f). Thus init is onto the square for every admissible frame. Adding such a generating layer independently to each atom excludes no atomic valuation.

Surjectivity is not injectivity. Even at positive intensity, Θ and 1 − Θ may yield the same observation. This follows from the specified symmetry of Φ, not from any hypothesis about the origin of meaning.

:L20–L23, L79. The standard frame witnesses existence. Propositional completeness does not require the frame assumptions.

---

# 09   A definition of recognition

Let S be a state space, O an observation space, o : S → O a measurement and P a property of states. We call P recognizable through o if there exists a rule D on observations such that D(o(s)) holds exactly when P(s) holds, for every s.

## Theorem 3 · Indistinguishability criterion

> P is recognizable through o  ⇔  for all s,t, o(s) = o(t) implies P(s) ↔ P(t).

**Proof.** If D exists, equal arguments give equal answers. Conversely, let D(y) hold if some state with property P produces y. For y = o(s), if P(s) holds, s itself is a witness. If D(y) holds, any witness has the same observation as s and therefore agrees with s on P. This proves both directions.

This rule D is an existential predicate. Finding a witness might require searching an infinite domain for which no enumeration is available. Existence of D does not imply a terminating decision program.

## From global recognition to local certification

For an observation y let C(y) be the set of states producing y. If P varies on one such set, no rule works correctly for every observation. Yet another set C(z) may still force P. For a particular record we require both conditions:

> At least one state is compatible with the data, and every compatible state satisfies P.

The first condition prevents an infeasible record from serving as evidence for every property. Starting with an actual state s, the states sharing its observation always include s. When importing a file, the checker must establish feasibility instead of assuming it.

:L24–L26 give the general criterion. L31 applies it to a particular measurement history (§14). Recognition here means determining a property from information, not consciousness.

---

# 10   What can all formulas tell us?

Suppose an observer may ask about every finite propositional formula and receives both bits at each threshold r in a chosen set D. The underlying real numbers are inaccessible. Can infinitely many complex questions compensate for a gap between thresholds?

## Definition · Answer profile

For a valuation v put H_D(v)(r,φ) = πr(E(v,φ)). This is a mathematical function of a threshold and a formula. Write H_D(v) = H_D(w) when all corresponding answers agree. The two bits determine all four signs. D may be empty; ordinarily D lies in (0,1].

## Lemma 4 · Comparing atoms suffices

Two profiles agree if and only if for every r in D and every atom p, the pairs πr(v(p)) and πr(w(p)) agree.

**Proof.** Necessity follows by taking a single atom as a formula. For sufficiency use Theorem 1: at each r the projected valuations coincide, so evaluating the same formula on them gives the same result. No bound on formula depth is needed.

@cuts
## A gap inference cannot repair

Let D = {0.25, 0.50, 0.75}. Change the support of one atom from 0.55 to 0.70, leaving all other coordinates fixed. At the three thresholds both values give yes, yes, no. By the lemma no compound formula detects the change. Add a test at 0.60 and the atom itself distinguishes the two valuations.

:L52, using L02. Formulas here use only the four connectives of §04. Adding numerical comparisons or new connectives may change the conclusion.

---

# 11   When can we recover the valuation?

## Theorem 5 · An application of level cuts [13,14]

Let D be any set of real thresholds. The following are equivalent:

**(i)** For all valuations v,w with coordinates in [0,1], H_D(v) = H_D(w) implies v = w.

**(ii)** For every 0 ≤ x < y ≤ 1 there exists r in D such that x < r ≤ y.

**Sufficiency.** If v and w differ, they differ on one side of some atom. Exchange the valuations if necessary to obtain x < y. By (ii) choose r in (x,y]. At r, x fails and y passes. The atom itself gives different answers, contradicting profile equality.

**Necessity.** Suppose some (x,y] contains no threshold from D. Set v(p) = (x,x) and w(p) = (y,y) for every p. Each r in D either satisfies r ≤ x or exceeds y. Both coordinates therefore give identical bits across the valuations. Lemma 4 gives identical profiles, yet v differs from w. Thus (i) fails.

The left endpoint must be excluded: at r = x both values pass. The right endpoint is included: at r = y only y passes. If x and y are restricted to a finite grid, the impossibility for finite lists below no longer applies.

## Three consequences

**All admissible thresholds** suffice: choose r = y. **All admissible rational thresholds** also suffice by density of the rationals. No particular pair requires an irrational threshold.

**No finite set suffices on the whole interval.** If there is no threshold in (0,1], even 0 and 1 are indistinguishable. Otherwise let m be the least positive threshold in the interval. Then (0,m/2] is missed.

:L53–L56 and L59. For the connection with fuzzy cuts see Appendix G. Injectivity on a bounded domain does not give a procedure that outputs an exact real after finitely many queries.

---

# 12   Hidden structure remains invisible

Let s be a family assigning each atom n a generating state s(n) in a common frame G. Its initial valuation vₛ(n) = init(s(n)) yields the passive profile H_D(vₛ). We call a side **quasivant** if α = 0 but Θ differs from the neutral vector. A state satisfies Q when both sides are quasivant.

## Theorem 6 · Two distinct losses of information

In any admissible frame, if D satisfies the separation condition in §11, two passive profiles agree exactly when the initial images agree atom by atom. Nevertheless, for every D and every atom k, no decoder of passive profiles recognizes Q at k for all state families.

**Proof.** Apply Theorem 5 to the bounded images for the first assertion. Equal images give equal profiles by substitution. For the second assertion assign state A to every atom of one family and B to every atom of the other.

| On both sides | α | Θ | Initial image | Q |
| State A | 0 | All 0 | (0,0) | Yes |
| State B | 0 | All 1/2 | (0,0) | No |

The assumption d ≥ 1 makes the structures distinct. Multiplication by zero makes the two images equal for any admissible Φ. Every threshold and formula therefore gives the same answer. Apply Theorem 3 at k. A single rule cannot return both correct values of Q.

## What was lost before inference?

A new test can fill a gap in D. But when two states already agree under init, even the set of all thresholds cannot separate them. We must change what is observable, not merely ask more questions about the same image.

:L20, L24–L26, L57–L58. This synthesis of existing results is not a proposed new principle of information theory.

---

# 12a   Can silence rule out Q?

Failure of a universal decoder does not preclude conclusions from individual records. Fix a frame G, an atom k and a profile actually generated by a state family s. States may be chosen independently across atoms. D is arbitrary, possibly empty.

## Theorem 6a · Classification at each passive profile

Write z = (0,0). Atom k has the **silent signature** if at every r in D the projection of init(s(k)) agrees with the projection of z.

| Data at k | Certify Q? | Certify not Q? |
| Same signature as z | No | No |
| Different signature from z | No | Yes |

**Proof.** Q implies init = z. Since k is itself a formula, any answer differing from the signature of z rules out all Q states. Conversely, given a matching signature, replace only the state at k by A and then by B from §12. Each replacement preserves every atomic bit at thresholds in D. Lemma 4 therefore preserves even formulas involving both k and other atoms. Two possibilities with opposite answers to Q remain compatible.

## Two misreadings of zero

With D = {0.5}, the pair (0.4, 0.1) gives 00. Someone who sees only those bits cannot rule out Q, although someone who knows the original pair can. Add threshold 0.4 and support reaches it exactly, ruling out Q.

If D separates every pair of numbers, silence is equivalent to the image being z. If D is empty every image is silent. The same criterion covers both cases without changing Q.

> No feasible passive profile certifies Q on this domain. Some profiles do refute Q.

:L52, L57, L66–L67. Equations coupling atoms may invalidate replacement at k. For arbitrary imported profiles, check feasibility first.

---

# 12b   Is the generating layer necessary?

To test the motivation for the model, compare a system retaining only (t,f) with one retaining α and Θ. We must specify exactly what the first system retains and which questions both systems must answer.

## Proposition A · Passive observations: the same valuations

For any frame G and unrestricted families of states over the atoms, the range of init applied atom by atom is precisely the set of valuations in the unit square. One inclusion follows because α and Φ lie in [0,1]. For the other, choose neutral structures at every atom and set the intensities to the two desired numbers.

No passive propositional formula forces the use of the generating model to account for this set of valuations. This need no longer follow under a shared law coupling atoms or states at different times.

## Proposition B · Active observations: when do two numbers fail?

Consider the two-measurement protocol of §13a. If it recognizes Q, no deterministic function of the initial pair can reproduce its complete response for every state. Otherwise composing that function with the Q decoder would decode Q from init, contradicting the pair in §12.

| Model | Can it reproduce the response? |
| Retain exactly init | No, if the protocol recognizes Q. |
| Store extra information | Not ruled out. The additional information must be specified. |
| Encode by two other numbers | Outside the claim. This is not a dimensional lower bound. |

This distinction supplies a testable reason to retain source information. It does not prove that α/Θ is unique, minimal or a true description of a physical object.

:L20–L26, L69, L79, L82. The question is related to observability and indistinguishable states in systems theory [15].

---

# 13   Change the measurement, not its frequency

The limitation in §12 concerns passive observation. Consider a stronger protocol in the standard one-dimensional frame. Each side gives e(α,θ) = α(1 − 2|θ − 1/2|). Assume two equivalent copies of the initial state are available, or that the state can be restored exactly between experiments.

| Experiment | Intervention | Output |
| Read intensity | Keep α and set θ = 1/2 | α |
| Read structure | Set α = 1 and replace the original θ by θ/2 | θ |

In the second experiment θ/2 lies in [0, 0.5], so 1 − 2|θ/2 − 1/2| = θ. Applying the protocol on both sides returns two pairs of reals and recovers all four scalar coordinates. These determine Q. This result is conditional on the specified protocol, not a default capability of a sensor.

## A control case

Run the operations in sequence without restoration. The first replaces the original structure by 1/2. The second therefore reads 1/2 whatever the initial structure. A procedure with almost the same verbal description loses precisely the information we wanted.

## Does time itself reveal information?

Let U be a deterministic update. If o(s) = o(t) always implies o(U(s)) = o(U(t)), induction gives identical observation histories at every time. Extending the history, even indefinitely, cannot distinguish these states.

Without this stability condition the conclusion can fail. A device reading only the first bit of (a,b) cannot see b. If the bits are exchanged after the first step, the next reading reveals b. This is a mathematical counterexample, not the default dynamics of Nullivance.

:L27–L30. Two exact readings are different from two thresholded or noisy readings.

---

# 13a   Recognizing Q versus recovering the state

Return to an arbitrary frame G with d ≥ 1. Each side has structure x in K = [0,1]^d, neutral point η and intensity α. Measure two equivalent copies, retaining exact reals. The first intervention sets structure to η. The second sets intensity to 1 and halves every original structural coordinate. Both interventions remain in the admissible domain.

> Write g(x) = Φ(x/2). Each side returns (α, g(x)). Let R collect both sides’ data.

## Theorem 6b · Two necessary and sufficient conditions

**Recognition of Q.** A decoder of Q from R exists exactly when, for every x in K, g(x) = g(η) implies x = η. Only the neutral response needs a unique preimage.

**State recovery.** R is injective exactly when g is injective on all of K. Recovery here means unique determination on the image, not a finite numerical algorithm.

## Proof

Under the first condition, test on each side whether α = 0 and the response differs from g(η). Both tests pass exactly when Q holds. If the condition fails, choose x distinct from η with the same response. On both sides take zero intensity and structure x in the first state, η in the second. R agrees but Q differs.

If g is injective, equality of R gives equality of intensities and forces corresponding structures to agree. Conversely, if distinct x and y have the same response, use them on both sides respectively with intensity zero. Distinct states produce the same R. Adding the initial images cannot separate this pair either: both are (0,0).

:L68–L70. The last assertion about adding the initial image follows on paper from the same counterexample. We do not assume such interventions are available on real devices.

---

# 13b   Three frames, three levels of discrimination

In one dimension let h(x) = 1 − 2|x − 1/2|. Each Φ below takes values in [0,1], is symmetric under reflection about 1/2 and equals 1 at x = 1/2. All three are admissible frames. Evaluating on the left half gives h(x/2) = x for x in [0,1].

@responses

| Φ(x) | g(x) = Φ(x/2) | Recognize Q | Recover state |
| 1 | 1 | No | No |
| abs(2h(x) − 1) | abs(2x − 1) | Yes | No |
| h(x) | x | Yes | Yes |

**Flat frame.** Both intensities remain readable, but changing the structure leaves the response unchanged. Symmetry and normalization at neutrality do not ensure observability of structure.

**Folded frame.** The response is zero only at 1/2. Both extremes 0 and 1 give 1. At zero intensity the observer can tell whether a side is non-neutral but cannot always tell which extreme it occupies. Applying Theorem 6b on both sides strictly separates the two tasks.

**Standard frame.** The response is the identity. The protocol in §13 meets the strongest requirement. The neutral response differs across the three plots; the decoder must know which frame is in use.

:L28–L29, L69–L73. Here abs denotes absolute value. The plots show the response g after intervention, not Φ or experimental data.

---

# 13c   When measurement errors overlap

Let o(s) be a family of real numbers indexed by i. An instrument may return any y with |y(i) − o(s)(i)| ≤ ε for every coordinate, where ε ≥ 0 is known. No probability distribution is assumed. A uniformly correct rule must answer P(s) correctly for every s and every admissible y for s.

## Theorem 6c · Required separation

> Such a rule exists if and only if for each s satisfying P and t failing P there is an i with |o(s)(i) − o(t)(i)| > 2ε.

**Necessity.** If every coordinate gap for an opposite pair is at most 2ε, choose y(i) to be the midpoint of the two values. The same record fits both states. One rule cannot give opposite answers.

**Sufficiency.** Answer yes if some state satisfying P is compatible with y. If the actual source satisfies P, it witnesses this condition. If it does not, any such witness would, by the triangle inequality, have every coordinate gap at most 2ε from the source, a contradiction. The rule is unconstrained on impossible data.

@noise

The separating coordinate may depend on the pair. No maximum over an infinite family is required. Nor does the theorem give a finite witness search. Setting ε = 0 recovers the equal-observation criterion of §09.

:L74. The error intervals are closed and readings are real. With rational records or coupled errors across channels, the midpoint may no longer be admissible.

---

# 13d   A limitation and a way around it

Apply §13c to the four entries of R with the same bound ε on each coordinate. Keep the frame fixed when comparing states.

## Corollary 6d · No uniform decoder on the whole domain

For any ε > 0 let δ = min(ε,1). Choose a non-neutral structure on both sides and keep it fixed across the two states. In s both intensities are zero. In t both equal δ. Only s satisfies Q.

The structural readings are unchanged; the intensity readings differ by δ. No coordinate gap exceeds 2ε. By Theorem 6c no uniformly correct decoder exists. The obstruction persists for injective g and requires no continuity of Φ.

## Proposition 6e · A domain with a guarantee

Restrict the possible states in advance. Impose two conditions on each side:

| Quantity | Guaranteed separation |
| Intensity | Either α = 0 or α > 2ε. |
| Structural response | For x distinct from η, the distance between g(x) and g(η) exceeds 2ε. |

Consider a pair with opposite Q values. The non-Q state has a side violating the condition for Q. If its intensity is nonzero, intensity itself separates the pair. If its intensity is zero, its structure must be neutral, whereas the corresponding side of the Q state is non-neutral. The second condition gives the required separation. Apply Theorem 6c.

For example, let g(x) = x and ε = 0.05. Allow α to be zero or at least 0.2, and x to equal 0.5 or lie in [0, 0.3] or [0.7, 1]. This domain contains both Q and non-Q states. The guarantee depends on the domain restriction.

:L75, L83–L84. These conditions suffice; necessity is not claimed. On an empty domain the assertion is vacuous. Certification of a record requires a compatible state.

---

# 13e   Can measuring destroy what we need to know?

Suppose we ask only whether the initial state was A. Measurements X and Y return one bit as shown. A strategy is a finite tree: stop and return a bit, or choose a measurement, read its result and enter the corresponding subtree. No fresh copy lets us return to the root.

| State | Is it A? | X | Y |
| A | Yes | 0 | 0 |
| B | No | 1 | 0 |
| C | No | 0 | 1 |

## Proposition 6f · Pairwise tests versus one strategy

Each pair can be distinguished if the pair is known in advance. X separates A from B, Y separates A from C, and either separates B from C. Now suppose that immediately after each reading all three states move to A.

**No tree is correct on all three states.** Stopping immediately gives a constant answer. Starting with X gives A and C the same bit and the same successor state. No matter how deep the subtree, all subsequent results agree. Starting with Y fails on A and B. These cases exhaust the possible roots.

**Control.** If measurements leave the state unchanged, ask X and, when X returns 0, ask Y. Conclude A only after two zeros. The immediate responses in the table have not changed; the transition rule has.

## A methodological consequence

Not every impossibility proof can exhibit a single fixed pair indistinguishable under all experiments. Here the witness depends on the first choice. Sontag [15, Example 6.1.7] distinguishes pairwise tests from one preset input sequence. Here even adaptive trees fail. Adaptive measurement trees also occur in state-machine testing [16].

:L76–L78. In the code true is X and false is Y. The target is an initial property, not the complete final state. This is a three-state model, not the default dynamics of α/Θ.

---

# 14   What noisy records warrant

For a fixed scalar state, let x list the two intensities followed by the two structural coordinates. Record j supplies four rationals y and a nonnegative error bound ε. Each coordinate i must lie in [yᵢ − ε, yᵢ + ε] and [0,1]. All records constrain the same x, without cross-coordinate equations. Intersect the intervals coordinate by coordinate.

## Four verdicts, not four truth values

| A feasible x with Q? | A feasible x without Q? | Verdict on the data |
| Yes | No | Confirm Q |
| No | Yes | Refute Q |
| Yes | Yes | Undetermined |
| No | No | No compatible state |

B means that both evidence channels reach threshold at one valuation. Undetermined means that two possible states disagree on Q. The notions are not interchangeable.

## Why does a finite test suffice?

We need only compare intensity with 0 and structure with 1/2. In a nonempty closed interval, if any point differs from the reference value, at least one endpoint does. If the reference value belongs to the interval, use the value itself. Try the endpoints and the reference on each coordinate, discarding candidates outside the intersection. The reference list has 3⁴ = 81 entries before filtering, not necessarily 81 distinct points.

Independence of the coordinate constraints lets us combine representatives while preserving the four comparisons defining Q. This is why rational code can certify a statement about all compatible real states. The argument need not apply to arbitrary properties or to added constraints such as x₁ + x₂ = 1.

Fix both intensities at zero and one structure at zero. If the other structure lies in [0.4, 0.6], both 0.4 and 0.5 are possible. Narrowing the last interval to [0.4, 0.45] confirms Q.

:L31–L32, L63. The example illustrates a box, not necessarily the result of a single reading. These rational records differ from the real noise model of §13c.

---

# 15   Three encounters with infinity

## Premises, objects and time

Infinite premises, an infinite domain of objects and an infinite stream of observations pose different problems. Compactness in §06 does not ensure that increasingly precise measurements yield a decision in finite time.

**Objects.** On a nonempty finite domain, the existential quantifier takes maximum support and minimum opposition; the universal quantifier does the reverse. The checked language has a fixed signature, no function symbols and classical equality. The repaired extended tableau is sound and complete for well-formed branches. A stronger claim that every closed replay trace certifies unsatisfiability of its grounded branch has a counterexample.

**Infinite domains.** At threshold 1 let support range over [0,1). Its supremum is 1 but no element reaches 1. Projecting the supremum gives 1; taking the supremum of projections gives 0. Commutation needs additional conditions. Correctness of answers from a finite equality checker gives no decision procedure for arbitrary predicates over infinite domains.

**Time.** The intervals [0,1/k] for k = 1,2,… intersect in {0}. Every finite prefix still admits positive numbers. The entire stream determines zero without any finite prefix certifying that equality.

## When can we stop?

Consider a history compatible with one scalar state s and a rational τ > 0 equal to the maximum of its two intensities. The rule resolutionReady on [τ] returns true exactly when some record has intensityFloor equal to τ. This floor is the larger of the two measured intensities after subtracting that record’s ε from each. The equivalence presupposes the condition on s; it does not reveal the true value. If the contact bit repeats from the start with positive period at most B, inspecting B positions suffices. With mere periodicity, N misses fit both a silent sequence and one first hitting at index N with period N + 1.

:L33–L39. L40 guarantees only correctness of returned answers for the specified finite-domain equality fragment. B is supplied, not inferred from a prefix.

---

# 16   When may we forget correlations?

Section 11 compared two valuations at many thresholds. We now compare two sets of valuations at one fixed threshold. Let A be a finite set of atoms and C a nonempty subset of a box [L,U] of independent coordinate intervals. We ask whether a signed formula holds at every member.

## Theorem 7 · Two bit patterns

Replacing C by the entire box preserves the answer to every signed formula over A if and only if C contains a valuation matching the bits of L and one matching the bits of U on A. The real corners themselves need not belong to C. The witnesses may differ.

**Sufficiency.** Each output bit is nondecreasing in the input bits: negation merely exchanges channels. To check universal attainment of the threshold on the box, test the lower corner; to check universal failure to reach it, test the upper corner. The witnesses transfer the universal answer from C to the relevant corner. The reverse implication follows from containment.

**Necessity.** Each coordinate is the support of a literal p or ¬p. If the lower pattern is missing, each member of C passes at some position where L fails. Disjoin the literals for all such lower-zero positions. T⁺ of the disjunction holds throughout C but fails at L. If the upper pattern is missing, each member misses some position where U passes. Conjoin the literals for all upper-one positions. T⁻ of the conjunction holds throughout C but fails at U. In each case the index set is nonempty since C is nonempty and contained in the box.

## A visible loss

Take C = {(1,0), (0,1)} and τ = 0.5. Both points support p ∨ ¬p. The smallest enclosing box contains (0,0) and offers no such guarantee. In contrast, (0,1) and (0.25, 0.75) both give 01, as do both corners of their tight box. Neither corner is one of the given points.

:L41–L42. C need not be finite. The patterns may change with the threshold. See §16a for L43–L44 and the scope of the proof.

---

# 16a   What if there are infinitely many atoms?

Theorem 7 bounds the number of atoms, not the number of valuations. The distinction matters because each formula in the language mentions only finitely many atoms.

## Proposition 7a · Agreement formula by formula, no common witness

Number the atoms from 0. In the box B all opposition levels are 0 and every support level ranges freely over [0,1]. Let C consist of valuations in B that are identically (0,0) from some index onwards. C contains the all-zero valuation. Fix 0 < τ ≤ 1.

| Statement | Result |
| Replacing C by B preserves all universal signed tests on finite formulas | True |
| A single member of C matches the upper pattern on all atoms | False |

**Proof.** Given φ, use structural induction to find N exceeding all indices in φ. At a binary node take the larger of the two bounds. For v in B, replace all pairs from N onwards by (0,0). The modified valuation belongs to C and the value of φ is unchanged. Every counterexample in B thus yields one in C. The converse follows by inclusion.

But every member of C has a position with zero support, whereas the upper corner has support 1 everywhere. No common witness exists. Extending Theorem 7 would incorrectly exchange “for every formula there is a witness” with “there is a witness for all formulas”.

## Back to finite tables

For a rational table, L43 validates the returned result when every row belongs to the box and the two boundary rows used by the test correctly represent its endpoints. These need not be original data rows. L44 proves minimality of the box constructed under its specification. Neither algorithmic statement replaces the semantic theorem for arbitrary C.

:L43–L44, L80–L81. L81 needs only the absence of a global support pattern; a global two-channel pattern is then absent as well.

---

# 17   Which memory suffices for which question?

Two rows may describe alternative possibilities or simultaneous constraints on one object. In the first case take a union of feasible sets. In the second take an intersection. The file format alone cannot tell an observer which operation is warranted.

## A check that leads back to the source

If all rows give independent intervals for the same state, retain the greatest lower endpoint and least upper endpoint on each channel. A lower endpoint exceeding an upper endpoint yields two witness rows. A reversed interval within one row is malformed input, not a conflict between two valid rows.

@history
In the figure the opposition channel is always [0,100]. Numbers denote percentages of the unit interval. Both histories are feasible. Their tight bounds, the rows supplying them and even the row counts coincide. The same saved state supports correct continuation with further measurements, yet cannot tell whether the second row originally had lower endpoint 30 or 35.

## Why is this still recognition theory?

Let S consist of accepted histories, o be the saved state and P mean “the original history was exactly A”. The figure gives two elements agreeing on o but differing on P. Theorem 3 rules out any exact decoder reading only o. An unambiguous encoding of a state need not encode its history unambiguously.

Given an independent original, sequential comparison finds the first difference, including missing or extra data. Two identically corrupted copies can still agree. Byte equality does not authenticate the creator.

:L45–L51, L64–L65. Continuation and recovery concern the Lean program and specified packet types, not arbitrary storage software.

---

# 18   Comparing like with like

When two systems share connective tables but ask about different consequence relations, calling them identical or entirely different says too much. We compare the value domain, the operations, the consequence relation and the information available about the inputs.

## Classical logic and Belnap–Dunn

Restrict atoms to T and F, omit ⊕ and consider support consequence. This recovers Boolean consequence. Both restrictions matter: T ⊕ F = N, and admitting B and N permits the countermodel of §06. Classical recovery does not validate every classical theorem in the full system.

FOUR with swap negation, conjunction and disjunction belongs to the established Belnap–Dunn framework [1]. With T and B designated, the embedding of the consensus-free fragment preserves and reflects consequence. Lean also checks a signed version of the embedding in the project’s encoding of FDE. The theorem relates two formal specifications. Identifying those specifications with the literature is a scholarly comparison.

## Bilattices and signed consequence

Arieli and Avron [2] study logical bilattices with prime bifilters. Let Dτ consist of pairs with t ≥ τ. In our square Dτ meets that criterion. Consensus is also familiar [3]. We claim no priority for the four-valued tables, consensus or completeness of FOUR calculi in general.

But T⁻ is not upward closed in the information order: (0,0) satisfies T⁻, while the higher point (1,1) does not. The same goes for F⁻. These two sets themselves cannot be prime bifilters under that criterion. This does not rule out translations into other languages.

The four signs can be encoded by support passing or failing if one may replace φ by ¬φ to query opposition. The four signs make the rules explicit; they are not four independent bits.

:L14–L19; [1–3]. Unsigned consequence in this comparison preserves T⁺ alone.

---

# 19   Where does the difference lie?

## Two-dimensional fuzzy logic

In the common propositional fragment, the clauses for negation, conjunction and disjunction in §04 have the same coordinate formulas as the corresponding clauses of the paraconsistent Gödel logic of Bílková and colleagues [4, Definition 4]. A one-dimensional fuzzy model cannot stand for the entire field. Their system also has implication structure and modal operators absent from this core. Work on consequence relations induced by filters [5] goes further than the choice of a single threshold.

In Nullivance, T⁻p is a requirement external to the formula. No formula ψ can make T⁺ψ express T⁻p at every FOUR valuation. Assign B to every atom. By induction every formula has value B, yet T⁻p fails. This distinguishes external tests from internal expression; it does not deny that other systems can express negative evidence.

## Knowability and finite information

Theorem 3 is a functional dependence criterion. Baltag and van Benthem [6] further study continuous and uniformly continuous dependence in topological settings. Vickers [7] studies finite observation via open sets; see also [19] on behavioural verification. Genin and Kelly [8] consider verification in statistical models. Here the existence of a decoder alone implies no continuity, error probability or learning rate.

## Why the two corners are not a new order principle

Let S be the realized bit patterns and I the bit interval between lower pattern l and upper pattern u. For S contained in I, the two sets are Egli–Milner equivalent exactly when S contains l and u: a member of S below l must be l itself, and dually for u. Conversely the endpoints supply the witnesses. See [9, after (4.4)]. What matters in §16 is that our small language already constructs a separating formula when either pattern is missing.

:L10, L41–L42. The Egli–Milner comparison is an argument on paper, not a separate Lean theorem.

---

# 20   From static questions to measurement strategies

## A small change in the experimental assumptions

In §13 we could use two identical copies. Both readings referred directly to the original specimen. We now have only one. A later reading depends both on the initial specimen and on our earlier measurement choices.

Write s₀ for the initial specimen and s for the current state. After a history h, keep the set B(h) of pairs (s₀,s) capable of producing that history. Initially the pairs are (s₀,s₀) in the specified domain. Upon choosing gate q and receiving y, keep the pairs allowing y and replace s by each admissible successor.

~B(h,q,y) = { (s₀,t) : some (s₀,s) belongs to B(h),
~              y is allowed at (s,q) and t is an allowed successor }.

An empty set means that the history is inconsistent with the model. For a nonempty set, stop with a label only when all initial components s₀ agree on that label. The question is Q(s₀), not Q(s).

## Order of choices

We choose the action before receiving the response. The next action depends only on responses already seen. If several errors can yield the same y, the strategy must handle them all. It cannot inspect the successor state and then choose a different branch for that same y.

> A measurement that separates a particular pair need not be a valid first move for a common strategy.

The following models allow continuous states and finitely many measurements. Each measurement costs one round even if we ignore its response. A preset schedule may stop early but cannot change its next action in response to readings. See [17, 21] on distinguishing trees.

:This is a description of possible states, not an executable data structure. Lean checks strategy correctness recursively on the tree. See also [21, §3.1] and [22].

---

# 21   When must the second question depend on the first?

## Read the right channel before erasure

Each side has intensity α and scalar structure θ. Neutrality means θ = 1/2. The positive intensity is always zero. Write a for negative-side intensity and d for the distance of the negative-side structure from 1/2. Let 0 < δ ≤ 1/2. Each specimen belongs to exactly one class below.

| Class | Promise | Initial Q means |
| Positive-side θ ≤ 1/2 − δ | d > 0; a = 0 or a ≥ δ | a = 0 |
| Positive-side θ ≥ 1/2 + δ | a = 0; d = 0 or d ≥ δ | d > 0 |

Reading any quantity resets its entire side to (0,1/2). Every reading may err by at most ε ≥ 0. To decide whether to read a or the negative-side θ, first read the positive-side θ. If 2ε < δ, comparison with 1/2 identifies the class.

In the first class read a and accept Q if the response is below δ/2. In the second read the negative-side θ and accept if the response differs from 1/2 by more than δ/2. Thus two rounds suffice.

## Why a preset schedule fails

In the first class two specimens with the same negative-side θ but different a force us to read a before erasing that side. In the second, two with equal a but different θ force the opposite choice. No preset schedule can do both. Later readings cannot undo erasure. When 2ε ≥ δ, the second-class pair with d equal to 0 and δ admits a common midpoint even for the right measurement.

> A winning strategy of depth at most k exists exactly when k ≥ 2 and 2ε < δ.

Without the cross-side promise both pairs can share the same positive side. There is no routing signal and even exact measurement need not suffice.

:M01–M03. The adaptivity result depends on this erasure rule and prior domain; it need not transfer to other devices.

---

# 22   Measuring one side changes the other

## When the signal is not yet strong enough

Keep the two negative-side promises in §21 but set the initial positive-side θ to exactly 0 or 1 respectively. Each positive-side reading erases that side and replaces a by F(a) and the negative-side θ by 1/2 − J(d). Both maps are nondecreasing, fix zero and return values in [0,1/2] on nonnegative inputs. Even after erasure, another positive-side reading still affects the negative side. Reading the negative side directly erases both sides.

Let t(U) be the least positive number of iterations of U starting at δ that yields a value greater than 2ε, or infinity if none exists. The two branches may need different waiting times. The minimum worst-case budget is

> K = 1 + max(t(F), t(J)).

One final round reads the negative side. If both times are finite, the first response suffices to distinguish 0 from 1. Use it to select which map to track. By monotonicity every initial level at least δ crosses the bound when the trajectory from δ does.

Conversely, in each class compare levels 0 and δ on the relevant channel. Reading the wrong channel erases the opportunity. Reading the right channel too early permits a common midpoint response. Positive-side readings do not distinguish the two specimens within that class.

## Numerical illustration

Take F(x) = min(2x,1/2), J(x) = min(4x,1/2), δ = 1/64 and ε = 1/16. The value must exceed 1/8. Three iterations of F only reach equality; four exceed it. J needs two. The fast branch thus costs three rounds, the slow one five.

If F is identically zero the two levels on that branch merge after the first pulse. Failure to find a signal within k steps does not normally prove permanent loss. Here we have the stronger fact of identical states.

:M04–M06. The F and J example is a calculation on paper. The cost counts measurement rounds, not machine operations or elapsed time.

---

# 23   Learning the direction too late

## A correct pulse amplifies; a wrong one cancels

Let c = 1/4, 0 < δ ≤ c and ε ≥ 0. Every reading may err by at most ε. Amplitude x is zero or in [δ,c]. Direction b is +1 or −1. The positive side is (0,0) or (0,1) respectively. The negative side is (a,θ) = (x,c−bx). Since c differs from 1/2, initial Q holds exactly when x = 0.

Listening reads positive-side θ and resets that side to (0,1/2). A pulse u = ±1 does the same and also replaces the negative side by (z,c−z), where z = min(c,|a + u(c−θ)|). Choose u before receiving the response. Directly reading a or negative-side θ erases both sides after the response.

| Initial direction | Pulse + | Pulse − |
| + | min(c,2x) | 0 |
| − | 0 | min(c,2x) |

When 2ε ≥ δ, an immediate direct reading lets amplitudes 0 and δ of the same direction share a midpoint. A wrong pulse merges them. Listen first. After the first correct pulse use positive pulses. Finally read a, accepting Q if y ≤ ε. After n pulses the largest separation for this pair is min(c,2ⁿδ).

## Three regimes with η = 2ε

| Condition | Minimum budget | Preserve all distinctions before the final read? |
| η < δ | One direct reading | Yes |
| δ ≤ η < c | Listen, n pulses, read; least n with 2ⁿδ > η | No |
| c ≤ η | No finite budget | No winning tree |

In the middle regime all earlier listening responses can agree on direction +. The pair 0, δ rules out a final reading at this stage. The distinct amplitudes max(c/2,δ) and c must merge at the first pulse by saturation or cancellation. Preserving a label does not preserve every distinction.

:M07–M09. After a pulse both outputs depend on z alone. Two degrees of freedom do not survive. Preservation here ends before the destructive final reading, unlike §26.

---

# 24   Two dimensions and two sources of error

## From a curve to a two-dimensional domain

Set C = 1/2. Fix the positive side at (0,0). Write the negative side as (a,C−b), where a and b vary independently in [0,C]. Initially each coordinate is zero or at least δ, with 0 < δ ≤ C. This domain contains a square of positive area when δ < C. The target becomes

> Q(s₀) holds exactly when a₀ = 0 and b₀ is nonzero.

The specimen (0,δ) satisfies Q, while (0,0) and (δ,δ) do not. Reading one coordinate alone cannot suffice. The Q set lies on the boundary; the two labels do not divide the square into two regions of positive area.

## One measurement round

| Step | Rule |
| Read | Gate 0 reads a, gate 1 reads b. A real response may err by at most ε and is not clipped to the domain. |
| Transform | Apply G(x) = min(2x, 1/4 + x/2) to both coordinates. Gate 0 maintains order; gate 1 swaps them. |
| Transition error | Each successor coordinate may deviate by at most ρ from its nominal value but must stay in [0,C]. |

Both ε and ρ are nonnegative. There is no assumption of probabilistic independence. The strategy must be correct even under adversarially coordinated errors. Measurements taken merely to wait still change the specimen.

Without transition error, G is invertible: for output y ≤ 1/3 take y/2; for y > 1/3 take 2y−1/2. The swap is also invertible. Unlike §23, the nominal step preserves two degrees of freedom. Dependence of both outputs on both inputs is added separately in §26.

:M10–M11, M25–M26. These device assumptions do not follow from FOUR. Compare [18] on distinguishing nonlinear models in continuous time. Here time is discrete and the target concerns the initial state.

---

# 25   The recognition window

Track an original coordinate through the swaps. Let L follow the highest path from zero. Start H at δ, moving as close to L from above as possible, then following L after contact. Set L₀ = 0 and H₀ = δ. At each step:

~L next = min(C, G(L) + ρ)
~H next = max(L next, G(H) − ρ)
~Index n is clear if Hₙ − Lₙ > 2ε.

While separated, every path from zero is at most L and every path from a positive initial level is at least H, by monotonicity of G and the two error bounds. After contact H is a legal adversarial choice, no longer a lower bound on every positive path.

@window

Figure 8. For δ = ε = 1/16 and ρ = 1/64 the gaps in units of 1/128 are 8, 12, 20, 29, 21.5, 6.75 and 0. Indices 2, 3 and 4 are clear. Index 0 is the first round.

> A winning strategy within k rounds exists exactly when at least two clear indices are less than k. The minimum budget is the second clear index plus one.

**Sufficiency.** Wait using gate 0. At the first clear time use gate 1 and compare with L + ε to test whether the original b was zero. If so, reject. Otherwise after the swap gate 1 tracks the original a. Wait with gate 0 and read gate 1 at the second clear time. Accept if the response is at most L + ε.

**Necessity.** Run the three specimens of §24 along L and H. At unclear times L + ε is a common response. At the only clear time, if any, the Q specimen agrees on the queried coordinate with one of the others. Keep that pair for subsequent common responses. The tree must give the same answer to opposite labels.

:M12–M16, M27–M33. A preset schedule suffices. If ρ > 0 then L = C for n ≥ C/ρ. If ρ = 0 eventual success is equivalent to 2ε < C.

---

# 26   Recognizing a property while losing detail

## Preserve labels or preserve all distinctions?

In one measurement tree, two paths sharing a response history underwent identical actions. If they differ in original label but reach the same state, their remaining responses can agree. Correctness therefore prevents such mergers. A stronger condition also rules out mergers of distinct initial specimens with the same label at every step, including after the last reading.

In the model of §24, a strategy can both decide Q and preserve every distinction exactly when two clear indices occur within budget and, in addition, ρ = 0 or δ = C.

For ρ = 0 the nominal step is injective. If ρ > 0 and δ < C, set the first queried coordinate to zero in both specimens. Use max(δ,C−ρ) and C for the other coordinate. They differ, yet both can answer zero and move to the same point. When δ = C only four specimens remain. If two clear times exist, the first two times are already clear. Two readings can separate both bits before any collision.

## Mixing both outputs

After amplification and routing, call the coordinates u,v. Replace them by (1−w)u + wv and wu + (1−w)v before applying transition error. For 0 < w < 1/2 the determinant is 1−2w > 0. The image of the full domain contains the square [w/2,(1−w)/2]². At w = 1/2 the two outputs coincide.

Each coordinate moves by at most w/2 under mixing. Winning in the base model with radius ρ + w/2 suffices. When ρ ≥ w/2, winning with ρ − w/2 is necessary. Both implications apply to ordinary and strong success: keep the same tree and restrict the possible paths. Do not use the inner bound for ρ < w/2.

:M15, M17–M21, M24. Injectivity of the nominal step does not imply recovery of the original point from the responses. For δ = 1/2 see also M35 on the first two rounds.

---

# 27   An example requiring exactly four rounds

Take δ = ε = 1/16, ρ = 1/64 and w = 1/128. Each step routes according to the gate and then mixes. The comparison radii are 3/256 and 5/256. The table gives H − L in units of 1/256; the gap must exceed 32 for clarity.

| Index | 0 | 1 | 2 | 3 |
| Inner problem | 16 | 26 | 46 | 67.5 |
| Outer problem | 16 | 22 | 34 | 48.5 |

**Why do three rounds fail?** Among the first three columns even the inner problem has only one clear index. Any winning strategy for the mixed model must also win against the transitions of the inner problem. That is impossible in three rounds.

**What can four rounds achieve?** The outer problem already has two clear indices. A strategy robust to this wider range of errors also handles the specified mixing.

| Round | Gate | Rule |
| 1 and 2 | 0 | Ignore the responses but still perform the transitions. |
| 3 | 1 | If y ≤ 31/256, stop and reject Q. Otherwise continue. |
| 4 | 1 | Accept Q if y ≤ 51/256; otherwise reject. |

The cutoffs are L + ε in the outer problem. This policy attains the bound; uniqueness is not claimed. The inner radius is positive and δ < C, so no finite strategy can both win and preserve every original distinction.

> Inability to recover every detail is different from inability to answer the question.

:M22–M23 establish optimality and the limitation on preservation. The supplement PrintedPolicy.lean checks both cutoffs for this particular tree. There are no probabilistic assumptions.

---

# 28   Conclusions and three open problems

## What carries over?

Whether a summary suffices depends on the question. For formulas a cut can preserve signs at one threshold but discard magnitudes. For hidden states two tests may determine Q without determining the specimen. In a dynamic process a history may identify initial Q although some specimens with the same label have merged. These results use three different compatibility relations.

The third result still holds when we express Q as a condition on two bits. It does not require FOUR as a unique foundation. This limits the claim about the contribution of the logic and allows the dynamical theorem to be checked independently.

## I. When the bounds disagree

Let δ = 1/2, ε = 0, w = 1/4 and ρ = 1/8. The inner radius is zero and the outer radius 1/4. In two rounds the inner test gives two clear indices but the outer test only one. This gap in the bounds does not imply impossibility.

In fact two rounds suffice here. Read b exactly. If b = 0, Q is false. If b = 1/2, after swapping and mixing the nominal value at gate 1 is 1/8 + 3a/4. For a = 0 the second reading is at most 1/4; for a = 1/2 it is at least 3/8. See MixedGap.lean. This special case does not settle the general problem.

For fixed rational parameters and finite horizon we can split the min branches, express histories by linear inequalities and eliminate quantifiers [24]. Appendix I explains why. A compact Lean-verified checker for mixing remains open.

## II. Finite certificates for correlated domains

With cross-coordinate constraints we need to prove nonemptiness, then find the two bit patterns or a separating formula. Strict inequalities at the boundary must stay strict.

## III. Minimum memory for future questions

Merge histories only if every admissible continuation preserves the required answers. We need a lower bound on distinct classes and a representation meeting it. Correct restart does not establish optimal memory.

:Three problems remain open. Round counts do not establish hardware latency, cognition or physical safety.

---

# A   Research map

These numbers refer to design decisions (DR), not theorems. Each row identifies a question addressed in this monograph. The source inventory records file hashes. The L index selects statements used in the arguments.

| Records | Objects and scope of inference |
| 0001–0006 | Syntax, two evidence levels, four signs, tableaux and the generating interface. Distinguish logic from hypotheses about the source. |
| 0007–0020 | Finite-domain quantifiers, equality, grounding and progressing search. Some proof routes through replay were refuted. |
| 0021–0026 | Arbitrary domains, the supremum obstruction and decidable equality fragments. |
| 0027–0039 | Recognition criteria, active measurement, errors, common histories, witnesses and small infeasibility certificates. |
| 0040–0071 | Stopping conditions, earliest prefixes, identifying data occurrences and counting comparisons. |
| 0072–0085 | Limits of finite summaries, pointer and archive checks, and the relation between evidence and knowledge. |
| 0086–0113 | Discrete threshold tests, countable families, one-sided certificates, buffers and resuming a search. |
| 0114–0136 | Decreasing errors, missing data, exact threshold contact and the limits of finite queries. |
| 0137–0152 | Finite generators, periods, certified bounds and transfer through sign-preserving relations. |
| 0153–0186 | Stream generation, external input, decoding and restoration. Measures of work and live list nodes are model-dependent. |
| 0187–0191 | Boxes, compatible sets, counterexamples, audits, bit patterns and construction of an enclosing box from a table. |
| 0192–0197 | Byte files, union versus intersection according to row semantics, updates, recovery and limits of historical information. |

:DR-0198–0201: destructive measurements, cross-activation, steering and two-dimensional dynamics (§§20–27). See [10–12] and [20].

---

# B   Verification scope and reproduction

## Source snapshot

Use [20], commit 55bc550, Lean 4.32.1. The verification gate traced 230 modules from the root and ran 64 audit files. The accompanying receipt lists 301 inputs and exit codes for 66 commands. This is not peer review.

Within L01–L84 the supplement FoundationProfile.lean is outside the library and accounts for L52–L60 and L66–L84. M01–M40 select statements from the four latest milestones; they are not exhaustive. MixedGap.lean checks the example in §28 and PrintedPolicy.lean checks the tree in §27. Each has a corresponding log.

Review package, supplementary proofs and logs · GitHub | https://github.com/lamtung0487-droid/nullivance-logic/tree/9465b597722ac5105b761da0e7f5d20b0b2ce097/publications/DR0201-R3-V-RC1

## Boundaries

The printed logical dependencies of the L and M entries lie in the set propext, Classical.choice, Quot.sound. Do not generalize that statement to the entire library history. LibraryTrustValidation tracks native dependencies separately. Matching names in an index cannot certify every interpretation in prose.

## Reproduction

Download the exact source [20] and retain LF line endings. Run from its root using Python 3.11+ and elan with the pinned toolchain. Replace PAPER with the absolute path of the review package, located outside the source tree.

~python -B scripts/Test-LeanResearchGate.py
~python -B scripts/Verify-LeanResearch.py --jobs 1
~python -B "PAPER/audit.py" .
~python -B scripts/Test-PlaneRecognition.py

Rational examples do not replace proofs over the reals. Use the supplied SHA-256 inventory and instructions to verify the original package before rebuilding. Its hashes refer to that release, not this translation. The research gate does not replace the Zenodo DR0149-r3 audit.

:AI assisted with analysis, writing, formalization, checks, layout and English translation. This English edition of R3 does not supersede [12].

---

# C   Lean index: logic and observation

Prefix each name with Nullivance. Consult FoundationProfile.log for hypotheses before applying a result. L codes are local to this monograph.

~L01    Continuous.eval_mem
~L02    Continuous.exact_projection
~L03    Continuous.sat_projection
~L04    Continuous.latent_collapse
~L05    Metatheory.derives_iff_consequence4
~L06    Metatheory.derives_iff_consequenceC
~L07    Metatheory.consequenceCAt_iff_consequence4
~L08    Metatheory.compactness_consequenceC_set
~L09    Metatheory.non_explosion
~L10    Metatheory.signs_not_internalizable
~L11    Metatheory.oplus_not_definable
~L12    Metatheory.nd_incomplete
~L13    Metatheory.NDO.complete
~L14    Metatheory.consequence4OnClassical_iff_bool
~L15    FDE.consequence_iff_npl
~L16    FDE.signedConsequence_iff_npl
~L17    Dtau_prime
~L18    Tneg_not_prime
~L19    Fneg_not_prime
~L20    Generative.init_surjective
~L21    Generative.init_flip
~L22    Generative.quasivant_projects_N
~L23    Generative.polar_kills_intensity
~L24    Recognition.recognizable_iff_fiber_constant
~L25    Recognition.every_frame_silent_ambiguity
~L26    Recognition.quasivance_not_recognizable_after_processing
~L27    Recognition.stable_history_no_recognition
~L28    Recognition.passive_impossible_active_possible
~L29    Recognition.activeProbeSignature_injective
~L30    Recognition.sequential_neutralization_erases_structure

:01–04 semantics · 05–13 metatheory · 14–19 comparisons · 20–23 generation · 24–30 recognition.

---

# D   Lean index: limits and records

The prefix Nullivance. is again omitted. L52–L60 are supplementary declarations, not part of the earlier archived library.

~L31    Recognition.historyForces_iff_exists_known
~L32    Recognition.classifyHistory_complete
~L33    Recognition.stream_zero_clamp_iff_attained
~L34    Recognition.boundary_ready_iff_contact
~L35    Recognition.scanObservedContact_boundary
~L36    Recognition.scanObservedContact_cutoff_sharp
~L37    FiniteFO.qDerivesExtCore_iff_qconsequence4Sig
~L38    FiniteFO.ReplayGroundBoundary.unrestricted_ground_soundness_refuted
~L39    InfiniteFO.formula_projection_counterexample
~L40    InfiniteFO.checkedFiniteOpenEquality_sound
~L41    Recognition.FormulaBox.certifies_iff
~L42    Recognition.ThresholdPatterns.exact_iff_patterns
~L43    Recognition.PatternChecker.run_valid
~L44    Recognition.TableHull.least
~L45    Recognition.JointMeasurements.run_spec
~L46    Recognition.JointAppend.update_rebuild
~L47    Recognition.JointSnapshot.save_inj
~L48    Recognition.JointSnapshot.restore_resume
~L49    Recognition.ArchiveHistory.feasible_collision
~L50    Recognition.ArchiveHistory.no_decoder
~L51    Recognition.ArchiveHistory.accepted_iff
~L52    FoundationsI.profile_eq_iff
~L53    FoundationsI.recover_scalar
~L54    FoundationsI.faithful_iff
~L55    FoundationsI.allCuts
~L56    FoundationsI.rationalCuts
~L57    FoundationsI.passive_iff
~L58    FoundationsI.latent_loss
~L59    FoundationsI.finite_loss
~L60    FoundationsI.complementary_obstruction

:31–36 histories and time · 37–40 quantifiers · 41–51 data · 52–60 supplementary proofs.

---

# E   Lean index: measurements and limits

Use the prefix Nullivance. as in Appendix C. L66–L84 are in FoundationProfile.lean. The accompanying log gives full types and axiom dependencies.

## Additional library results

~L61    Metatheory.NDO.truthCore_equiv
~L62    Metatheory.truthCore_oplusFree
~L63    Recognition.boxWitnessCandidates_length
~L64    Recognition.ArchiveHistory.byte_spec
~L65    Recognition.ArchiveHistory.history_spec

## Passive classification, two interventions and error

~L66    FoundationsI.silent
~L67    FoundationsI.local_passive
~L68    FoundationsI.probe_eq
~L69    FoundationsI.active_iff
~L70    FoundationsI.full_iff
~L71    FoundationsI.flat_fails
~L72    FoundationsI.folded_read
~L73    FoundationsI.strict_gap
~L74    FoundationsI.noise_iff
~L75    FoundationsI.noisy_fails

## Strategies, infinite domains and sufficient conditions

~L76    FoundationsI.pairwise
~L77    FoundationsI.erased
~L78    FoundationsI.preserved
~L79    FoundationsI.init_range
~L80    FoundationsI.local_eval
~L81    FoundationsI.infinite_gap
~L82    FoundationsI.no_simulation
~L83    FoundationsI.side_gap
~L84    FoundationsI.margin_suffices

:L67 concerns generated profiles only. L69–L70 require exact measurements on copies. L74–L75 and L83–L84 use bounded real noise. L76–L78 check a specific finite system. L81 does not assume infinitary formulas.

---

# F   References and primary sources

Entries link to original records or full texts. The numbered citations in the text refer to this selected list for comparison of definitions and results, not an exhaustive literature survey.

## Semantics and consequence

[1] N. D. Belnap Jr. (1977). A Useful Four-Valued Logic. In Modern Uses of Multiple-Valued Logic, pp. 5–37. DOI 10.1007/978-94-010-1161-7_2. | https://doi.org/10.1007/978-94-010-1161-7_2

[2] O. Arieli & A. Avron (1996). Reasoning with logical bilattices. Journal of Logic, Language and Information 5, 25–63. DOI 10.1007/BF00215626. | https://doi.org/10.1007/BF00215626

[3] U. Rivieccio (2010). An Algebraic Study of Bilattice-Based Logics. arXiv:1010.2552. See the discussion of the two orders and bifilters. | https://arxiv.org/abs/1010.2552

[4] M. Bílková, S. Frittella & D. Kozhemiachenko (2022). Paraconsistent Gödel modal logic. Definition 4, clauses for negation, conjunction and disjunction. arXiv:2203.01237. | https://arxiv.org/abs/2203.01237

[5] S. Frittella & D. Kozhemiachenko (2024). Filter-induced entailment relations in paraconsistent Gödel logics. arXiv:2405.18262. | https://arxiv.org/abs/2405.18262

## Observation, knowability and order

[6] A. Baltag & J. van Benthem (2024). Knowability as continuity: a topological account of informational dependence. arXiv:2401.06962. | https://arxiv.org/abs/2401.06962

[7] S. Vickers (1989). Topology via Logic. Cambridge University Press, ch. 5, §5.1. | https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/Topology/Vickers1989TopologyViaLogic.pdf#page=63

[8] K. Genin & K. T. Kelly (2017). The Topology of Statistical Verifiability. EPTCS 251, 236–250. DOI 10.4204/EPTCS.251.17. | https://doi.org/10.4204/EPTCS.251.17

[9] A. Balan, A. Kurz & J. Velebil (2015). Positive fragments of coalgebraic logics. LMCS 11(3:18), p. 20. | https://arxiv.org/pdf/1402.5922#page=20

## Earlier Nullivance records · Trinh Tung Lam

[10] T. T. Lam (2026). Nullivance Logic: Foundations, Quantified Reasoning, and Certified Recognition. Zenodo, DR0149-r3. DOI 10.5281/zenodo.24058589. | https://doi.org/10.5281/zenodo.24058589

[11] T. T. Lam. Nullivance Logic. Lean sources through DR-0197, GitHub, commit 0fc2734. | https://github.com/lamtung0487-droid/nullivance-logic/tree/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c

[12] T. T. Lam (2026). Nullivance Logic: Exact Threshold Certificates and the Limits of Measurement Summaries. alphaXiv:2612.nullivance-logic-threshold-certificates. | https://www.alphaxiv.org/abs/2612.nullivance-logic-threshold-certificates

:[10–12] are earlier works in this project. For claims in this monograph use [20] and the supplements in Appendix B.

---

# G   Cuts, observation and scope of contribution

## Theorem 5 and fuzzy-set decomposition

Let U consist of pairs (atom, side) and put μ(p, positive) = t(p), μ(p, negative) = f(p). The atomic bits set to one at threshold r are exactly the u with μ(u) ≥ r. By Lemma 4, the formula profile and this family of cuts determine each other.

If D satisfies Theorem 5 then for each x = μ(u) we have x = sup({0} ∪ {r in D : 0 < r ≤ x}). Indeed, x is an upper bound, and for 0 ≤ y < x some r lies in (y,x]. This restates scalar reconstruction. The rational case appears in [13, (10)]. Condition (ii) on the admissible part of D is density from below in [14, Definition 1]. Theorem 3 of [14] is stated for a sequence dense from above; its proof uses density from below. These assumptions should not be conflated.

[13] H.-C. Wu (2013). Decomposition and construction of fuzzy sets and their applications to the arithmetic operations on fuzzy quantities. Fuzzy Sets and Systems 233, 1–25. DOI 10.1016/j.fss.2013.04.014. | https://doi.org/10.1016/j.fss.2013.04.014

[14] W. Wang & Z. Wang (2014). Total orderings defined on the set of all fuzzy numbers. Fuzzy Sets and Systems 243, 131–141. DOI 10.1016/j.fss.2013.09.005. | https://doi.org/10.1016/j.fss.2013.09.005

## Distinguishing states by experiments

[15] E. D. Sontag (1998). Mathematical Control Theory: Deterministic Finite Dimensional Systems, 2nd ed., §6.1, especially Example 6.1.7; §6.8 on realization. | https://sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf#page=277

[16] R. M. Hierons, G.-V. Jourdan, H. Ural & H. Yenigün (2008). Using Adaptive Distinguishing Sequences in Checking Sequence Constructions. SAC, 682–687. DOI 10.1145/1363686.1363850. | https://doi.org/10.1145/1363686.1363850

**Scope of contribution.** Compared with [12], this monograph focuses on determining Q, interventions, robustness to noise and single-specimen measurement budgets. The two-pattern result and file comparison already appear in [12]. We claim no priority for FOUR, level cuts or pairwise testing.

:The literature comparison and supremum formula here are arguments on paper. Lean checks injectivity criteria and the particular cases in §§10–11.

---

# H   From experiment trees to dynamics

## Supplementary index through DR-0201

Prefix: Nullivance.Recognition.Destructive. Full names and types appear in DynamicIndex.log. M01–03: §21. M04–06: §22. M07–09: §23. M10–40: §§24–28.

~M01    Alpha.exact_budget
~M02    Alpha.no_fixed
~M03    Alpha.unrestricted
~M04    Cross.exact_budget
~M05    Cross.minimum
~M06    Cross.no_fixed
~M07    Coupled.exact_budget
~M08    Coupled.strong_iff
~M09    Coupled.no_fixed
~M10    Plane.target_iff
~M11    Plane.plane_bijective
~M12    Plane.exact_budget
~M13    Plane.cutoff
~M14    Plane.clean_possible
~M15    Plane.strong_iff
~M16    Plane.check_spec
~M17    Plane.mixed_inj
~M18    Plane.square
~M19    Plane.sufficient
~M20    Plane.required
~M21    Plane.strong_required
~M22    Plane.demo_exact
~M23    Plane.demo_not_full
~M24    Plane.strong_sufficient
~M25    Plane.embed_inj
~M26    Plane.gain_strict
~M27    Plane.low_path
~M28    Plane.high_path
~M29    Plane.stuck
~M30    Plane.tracks_step
~M31    Plane.read_ok
~M32    Plane.necessary
~M33    Plane.strategy_ok
~M34    Plane.label_intact
~M35    Plane.early
~M36    Plane.mixed_label
~M37    Plane.outer_step
~M38    Plane.inner_step
~M39    Plane.floor_growth
~M40    Plane.before

---

# I   Recognition within a finite horizon

## An argument on paper for the mixed model (§28)

Fix rational parameters, including the mixing weight. After history h consider all compatible pairs (initial point, current point). Write U(h) when no two pairs differ in initial label. For ordinary recognition let R(h) always hold. For preservation, R(h) rules out two distinct initial points reaching the same current point.

~W(0,h) = R(h) ∧ U(h).
~W(d+1,h) = R(h) ∧ (U(h) ∨ (some gate q, all y: W(d,hqy))).

W(d,h) means we can win with d rounds remaining. Induct on d. If labels still disagree, we must choose a gate before seeing y. For each possible y select a winning subtree; conversely assemble those trees. Check R even after the final transition. At impossible histories U and R hold vacuously, issuing no knowledge certificate.

Split each minimum into two cases and quantify the intermediate states. At the root we obtain a closed sentence of linear real arithmetic [24]. This is neither a Lean algorithm nor a uniform stopping bound. Compare [21, §3.1] on labels in deterministic models, [22] on initial-state opacity and [23] on bounded-noise discrimination.

## Sources for §§19–28

[17] P. van den Bos & F. Vaandrager. State Identification for Labeled Transition Systems with Inputs and Outputs (2019). arXiv:1907.11034. | https://arxiv.org/abs/1907.11034

[18] X. Ni, M. Ornik, G. Chou & S. Coogan. Safe, Real-Time Active Model Discrimination and Fault Diagnosis for Nonlinear Systems via Differentiable Reachability (2026). arXiv:2606.19590. | https://arxiv.org/abs/2606.19590

[19] A. Achilleos & V. Kyriakou. A Topological Framework for Finite Behavioural Observations and Verification (2026). arXiv:2606.23975. | https://arxiv.org/abs/2606.23975

[20] T. T. Lam. Nullivance Logic. Lean sources and verification gate through DR-0201, GitHub, commit 55bc550. | https://github.com/lamtung0487-droid/nullivance-logic/tree/55bc55003e7e7aa652fbe6ceb21f2c67f5b55e1a

[21] L. Zhang & C. Xu (2026). Certified Task-Conditioned Active Observability, §3.1. arXiv:2609.28520. | https://arxiv.org/abs/2609.28520

[22] A. Saboori & C. N. Hadjicostis (2013). Verification of initial-state opacity in security applications of discrete event systems. Information Sciences 246, 115–132. DOI 10.1016/j.ins.2013.05.033. | https://doi.org/10.1016/j.ins.2013.05.033

[23] J. K. Scott, R. Findeisen, R. D. Braatz & D. M. Raimondo (2014). Input design for guaranteed fault diagnosis using zonotopes. Automatica 50(6), 1580–1589. DOI 10.1016/j.automatica.2014.03.016. | https://doi.org/10.1016/j.automatica.2014.03.016

[24] D. Monniaux (2008). A Quantifier Elimination Algorithm for Linear Real Arithmetic. arXiv:0803.1575. | https://arxiv.org/abs/0803.1575
