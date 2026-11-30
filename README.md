# jmv-expander

Small primes generate an expander graph on (ℤ/qℤ)*. This repository proves, in Lean 4, **Theorem 1.1 for
K = ℚ and Corollary 1.3** of D. Jao, S. D. Miller, R. Venkatesan, *Expander graphs based on GRH with an
application to elliptic curve cryptography*, J. Number Theory 129 (2009) 1491–1504,
[arXiv:0811.0647](https://arxiv.org/abs/0811.0647), on one theorem of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (a Lean proof of GRH for Dirichlet L-functions).
That theorem enters as an axiom; grh-lean is not rebuilt here. Nothing else is an axiom and there is no
`sorry`.

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Licence: Apache-2.0 (`LICENSE`, `NOTICE`).

## Provenance

The Lean code in this repository was written by AI agents (Anthropic's Claude) working under the direction of
Touko Ursin, and checked before release by a separate agent that had no part in writing it. The Lean kernel checks
every proof; no human mathematician has refereed the statements or this write-up. Corrections are welcome as
issues.

Companion projects named in this README: [chebyshev-bias](https://github.com/ToukoUrsin/chebyshev-bias).

## What is new

First formal proofs, as far as public sources show (searched 2026-11-30, see "Prior and parallel work"):

1. **Jao–Miller–Venkatesan Theorem 1.1 for K = ℚ**, all three parts: the degree asymptotic (1.5), the
   eigenvalue bound (1.6) and the bound (1.7) in terms of the degree, that is, the spectral gap of the
   Cayley graph of (ℤ/qℤ)* on the primes p ≤ x under GRH (`jmv_theorem_1_1`, `jmv_theorem_1_1_operator`,
   `jmv_theorem_1_1_seven`).
2. **Corollary 1.3**: rapid mixing of the random walk on that graph (`jmv_corollary_1_3`).
3. **The diameter and generation corollaries in this graph form**: for q ≥ q₀(B) and x ≥ (log q)^B any
   two units mod q are joined by a walk of every length t ≥ C·log φ(q)/log log q, so the primes
   p ≤ (log q)^B generate (ℤ/qℤ)* (`jmv_diameter`, `jmv_generation`).
4. **The prime character sum** Σ_{p ≤ x} χ(p) ≪ √x·log(xq) under GRH, for every non-principal Dirichlet
   character mod q, with an absolute constant (`prime_character_sum`).

Not first. These statements are proved here because the proof needs them; others formalized them earlier:

- **ψ(x, χ) ≪ √x·log x·log(qx) under GRH, uniformly in q** (here `psiChiPrimitive`, for primitive χ):
  [senamakel/conjectures-lean](https://github.com/senamakel/conjectures-lean), `conjectures/psi-grh`,
  26 Nov 2026, for all characters and with forms for arithmetic progressions. It is proved here again from
  Zeta23's explicit formula. That repository is GPL-3.0; no code from it is used.
- **ψ(x) − x and π(x) − li(x) under RH** (von Koch; here `psiZeta`, `prime_counting_li`):
  [hhh2210/rh-grh-consequences](https://github.com/hhh2210/rh-grh-consequences) (21–23 Nov 2026),
  [HaveMindHive/rh-consequences](https://github.com/HaveMindHive/rh-consequences) (27 Nov 2026),
  [HaveMindHive/schoenfeld-lean](https://github.com/HaveMindHive/schoenfeld-lean),
  [Kochimata-Sanae/grh-unconditional](https://github.com/Kochimata-Sanae/grh-unconditional) (29 Nov 2026),
  and google-deepmind/cryptids (the ψ bound under RH).
- **Generation of (ℤ/qℤ)* by small integers under GRH, Bach-type results**:
  senamakel/conjectures-lean (`bach-*-grh`) and
  [HaveMindHive/bach-sharp-stepA](https://github.com/HaveMindHive/bach-sharp-stepA) (28 Nov 2026).
  `jmv_generation` here (primes ≤ (log q)^B with B > 2, and only for q ≥ q₀(B)) is a by-product of the
  diameter bound. Bach's theorem (generators below 2·log² q) is stronger in range and is not proved here.

Not claimed:

- This project does not prove GRH. Every GRH-dependent theorem holds on the one theorem of
  lsernau/grh-lean that is taken as an axiom.
- K = ℚ only. The paper's Theorem 1.1 is for every number field and needs GRH for Hecke L-functions.
- The cryptographic part of the paper (Section 3 onwards) is not formalized.

## The theorem in plain mathematics

Let q ≥ 1, G = (ℤ/qℤ)* (the narrow ray class group of ℚ modulo q; the paper's n = 1, D = 1, "q = D·Nm" = q), x ≥ 2,
and S_x the multiset of the classes in G of the primes p ≤ x, p ∤ q, together with their inverses (2 elements per
prime). Γ_x = Cay(G, S_x) is the graph on G with an edge g — s·g for every s ∈ S_x; its adjacency operator is
(A f)(g) = Σ_{p ≤ x, p ∤ q} (f(p·g) + f(p⁻¹·g)). The eigenfunctions of A are the characters χ of G, with eigenvalues
λ_χ = Σ_{s ∈ S_x} χ(s); λ_triv = λ_1 = |S_x| is the degree.

Assuming GRH for Dirichlet L-functions:

1. **(1.5), (1.6).** There is an absolute constant C with, for all q ≥ 1, x ≥ 2:
   |λ_triv − 2·li(x)| ≤ C·√x·log(xq) and |λ_χ| ≤ C·√x·log(xq) for every χ ≠ 1, where li(x) = ∫₂ˣ dt/log t.
2. **(1.7).** For every B > 2 there is C = C(B) with |λ_χ| ≤ C·(λ_triv·log λ_triv)^(1/2+1/B) for all q ≥ 1, all
   x ≥ (log q)^B and all χ ≠ 1.
3. **Corollary 1.3 (rapid mixing).** For every B > 2 there are C > 0 and q₀ such that for q ≥ q₀, x ≥ (log q)^B and
   t ≥ C·log|G|/log log q, the random walk of length t on Γ_x from any vertex lands in any S ⊆ G with probability
   ≥ |S|/(2|G|).

Also proved (no GRH needed for the first three):
- the spectrum of A is exactly {λ_χ}; every character is an eigenfunction; Γ_x is undirected and |S_x|-regular;
- operator form of 1: every eigenvalue with an eigenvector orthogonal to the constants is ≤ C·√x·log(xq) in
  modulus, and ‖A f‖₂ ≤ C·√x·log(xq)·‖f‖₂ for f of mean zero;
- Lemma 2.1 of the paper **for the graphs Γ_x** (the paper states it for every finite regular graph), two-sided:
  nontrivial eigenvalues ≤ c < k and t ≥ log(2|G|/|S|^{1/2})/log(k/c) give probability between ½·|S|/|G| and 3/2·|S|/|G|;
- (GRH) Σ_{p ≤ x} χ(p) ≪ √x·log(xq) for every non-principal Dirichlet character mod q, absolute constant;
  ψ(x,χ) ≪ √x·log x·log(xq) for primitive χ, absolute constant; π(x) − li(x) ≪ √x·log x;
- (GRH) bonus: for q ≥ q₀(B) and x ≥ (log q)^B any two units mod q are joined by a walk of every length
  t ≥ C·log φ(q)/log log q in Γ_x (diameter bound), so the primes p ≤ (log q)^B generate (ℤ/qℤ)*;
  Remark 1.2(a): the bound (1.6) and the description of the spectrum for all quotient graphs Cay(G/H, S_x).

## The exact Lean statements (`JMVExpander/Main.lean`, namespace `JMV`)

Definitions (`JMVExpander/Defs.lean`):

```lean
def gens (q : ℕ) (x : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ q)
def unitOf (q n : ℕ) : (ZMod q)ˣ := if h : n.Coprime q then ZMod.unitOfCoprime n h else 1
def adj (q : ℕ) (x : ℝ) : ((ZMod q)ˣ → ℂ) →ₗ[ℂ] ((ZMod q)ˣ → ℂ)   -- (A f) g = ∑ p ∈ gens q x, (f (unitOf q p * g) + f ((unitOf q p)⁻¹ * g))
def deg (q : ℕ) (x : ℝ) : ℕ := 2 * (gens q x).card
def li (x : ℝ) : ℝ := ∫ t in (2:ℝ)..x, 1 / Real.log t
def eigenvalue (q : ℕ) (x : ℝ) (χ : (ZMod q)ˣ →* ℂˣ) : ℂ :=
  ∑ p ∈ gens q x, (((χ (unitOf q p) : ℂˣ) : ℂ) + (((χ (unitOf q p))⁻¹ : ℂˣ) : ℂ))
def stepUnit (q : ℕ) (x : ℝ) (s : ↥(gens q x) × Bool) : (ZMod q)ˣ := if s.2 then unitOf q s.1 else (unitOf q s.1)⁻¹
def walkEnd (q : ℕ) (x : ℝ) {t : ℕ} (v : (ZMod q)ˣ) (w : Fin t → ↥(gens q x) × Bool) : (ZMod q)ˣ := v * ∏ i, stepUnit q x (w i)
def walkProb (q : ℕ) (x : ℝ) (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) : ℝ :=
  ((Finset.univ.filter (fun w : Fin t → ↥(gens q x) × Bool => walkEnd q x v w ∈ S)).card : ℝ) / (deg q x : ℝ) ^ t
```

Main theorems:

```lean
theorem jmv_theorem_1_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (x : ℝ), 2 ≤ x →
      |(deg q x : ℝ) - 2 * li x| ≤ C * Real.sqrt x * Real.log (x * q) ∧
      ∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 → ‖eigenvalue q x χ‖ ≤ C * Real.sqrt x * Real.log (x * q)

theorem jmv_theorem_1_1_seven (B : ℝ) (hB : 2 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (x : ℝ), Real.log q ^ B ≤ x →
      ∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 →
        ‖eigenvalue q x χ‖ ≤ C * ((deg q x : ℝ) * Real.log (deg q x)) ^ (1 / 2 + 1 / B)

theorem jmv_corollary_1_3 (B : ℝ) (hB : 2 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ (q : ℕ) [NeZero q], q₀ ≤ q →
      ∀ x : ℝ, Real.log q ^ B ≤ x →
        ∀ t : ℕ, C * Real.log q.totient / Real.log (Real.log q) ≤ t →
          ∀ (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ),
            (1 / 2) * ((S.card : ℝ) / q.totient) ≤ walkProb q x t v S

theorem spectrum_adj (q : ℕ) [NeZero q] (x : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (adj q x) μ ↔ ∃ χ : (ZMod q)ˣ →* ℂˣ, eigenvalue q x χ = μ
theorem adj_character (q : ℕ) [NeZero q] (x : ℝ) (χ : (ZMod q)ˣ →* ℂˣ) :
    adj q x (fun g => ((χ g : ℂˣ) : ℂ)) = eigenvalue q x χ • (fun g => ((χ g : ℂˣ) : ℂ))
theorem eigenvalue_trivial (q : ℕ) [NeZero q] (x : ℝ) : eigenvalue q x 1 = (deg q x : ℂ)
```

Further statements in `Main.lean`: `jmv_theorem_1_1_operator`, `jmv_lemma_2_1`, `prime_character_sum`,
`prime_counting_li`, `psiChiPrimitive`, `psiZeta`, `jmv_diameter`, `jmv_generation`, and for the quotient graphs
Cay(G/H, S_x) (Remark 1.2(a)) `jmv_quotient_eigen`, `jmv_quotient_spectrum`, `jmv_quotient_bound`, `jmv_quotient_gap`
(statements of the Extras: `JMVExpander/Extras/Statements.lean`).

Reading notes. "Nontrivial eigenvalue" is rendered as λ_χ with χ ≠ 1 (with multiplicity: also when the graph is
disconnected or bipartite); `spectrum_adj`, `adj_character` and `jmv_theorem_1_1_operator` tie this to the operator.
`walkProb` is the proportion of the k^t step sequences (each step a uniformly random element of the multiset S_x)
whose walk ends in S; sanity lemmas in `JMVExpander/Sanity/` and `JMVExpander/Mixing/Walk.lean` (t = 0, 1, Markov step,
total mass 1, relation to A^t). O(·) with absolute constants is "∃ C, ∀ q, ∀ x ≥ 2"; in (1.7) C depends only on B; in
Corollary 1.3 C and q₀ depend only on B, uniformly in x ≥ (log q)^B, t, v, S.

## What is assumed

`JMVExpander/Upstream.lean` holds the only axiom:

```lean
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

axiom LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf
```

The definition is that of lsernau/grh-lean at commit `72fead1` (`grh/src/Statements.lean`), byte for
byte, and the statement is the theorem of that name in `grh/src/Main.lean` (the same line is in
`grh/Challenge.lean`). Every other name in it (`DirichletCharacter`, `LFunction`, `NeZero`) is Mathlib's.
It says that L(s, χ) ≠ 0 for Re s > 1/2, for every Dirichlet character of every modulus (except at the
pole s = 1 of the trivial character); with N = 1 it contains the Riemann Hypothesis.

**What upstream itself assumes.** grh-lean is a Lean proof based on Levent Alpöge's proof, with Claude.
Its README states that it uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, that it
has passed machine checks only, and that no mathematician has read it through. In an independent check
of this project on 2026-11-30, `grh-compact` at `72fead1` was built from source with upstream's own
versions (Lean 4.35.0, Mathlib `56a00585`): the build succeeded (9843 jobs, no error, no `sorry`),
`#print axioms LFunction_ne_zero_of_half_lt_re` gave `[propext, Classical.choice, Quot.sound]`, and the
statement typed out above was accepted as its type. So upstream assumes nothing beyond Lean's three
standard axioms. Its proof was not read and not replayed in the kernel for that check, and this
repository does not build it: the truth of the axiom is upstream's result.

**Version difference.** grh-lean proves the statement with Lean 4.35.0 and Mathlib `56a00585`
(2026-10-13). This project states it with Lean 4.36.0 and Mathlib `fc4f59e5` (2026-11-16, 835 commits
later); the upstream proof was never compiled at this project's versions. Between the two Mathlib
revisions, the files that define the objects of the statement (`LSeries/DirichletContinuation`,
`LSeries/ZMod`, `LSeries/HurwitzZeta*`, `DirichletCharacter/Basic`, `MulChar/Basic`, `Data/ZMod/Defs`,
`Data/ZMod/Basic`) differ in proofs, docstrings and added lemmas only: no definition changed. Also
checked in Lean at this project's revision: the function in the axiom equals the Dirichlet series for
Re s > 1, is differentiable away from s = 1, and for N = 1 is `riemannZeta`. So the axiom is the
grh-lean statement as read at Mathlib `fc4f59e5`.

**Other formalizations of GRH.** Nothing is taken from AxiomMath/erh-totally-real: for K = ℚ only
Dirichlet L-functions occur. That repository declares three axioms for results from the literature
(`averagedColmez`, `dkswDyadicUnits`, `dasguptaKakde`, in its `external.lean`); they play no role here.

Which theorem uses the axiom ("GRH" = `LFunction_ne_zero_of_half_lt_re`, "std" = `propext`,
`Classical.choice`, `Quot.sound`; all in the namespace `JMV`):

| theorem | axioms |
|---|---|
| `jmv_theorem_1_1`, `jmv_theorem_1_1_operator`, `jmv_theorem_1_1_seven`, `jmv_corollary_1_3` | GRH, std |
| `prime_character_sum`, `prime_counting_li`, `psiChiPrimitive`, `psiZeta` | GRH, std |
| `jmv_diameter`, `jmv_generation`, `jmv_quotient_bound`, `jmv_quotient_gap` | GRH, std |
| `jmv_lemma_2_1`, `spectrum_adj`, `adj_character`, `eigenvalue_trivial`, `jmv_quotient_eigen`, `jmv_quotient_spectrum` | std |

## Scope and limits

- K = ℚ only (the paper's Theorem 1.1 is for every number field K and narrow ray class groups, under GRH for Hecke
  characters; that needs GRH for Hecke L-functions and their explicit formula, neither used here).
- GRH for Dirichlet L-functions is an **axiom** of this project, not proved in it.
- Lemma 2.1 is proved for the Cayley graphs Γ_x only, not for arbitrary finite regular graphs.
- The constants C, C(B), q₀(B) are not explicit (they exist; no numerical value is extracted).
- Generation of (ℤ/qℤ)* is for B > 2 and q ≥ q₀(B) only; Bach's theorem (generators below 2·log² q) is stronger
  and is not proved here.
- Theorem 1.1 is stated for every q ≥ 1 (the paper has q > 1). For q = 1, 2 there is no nontrivial character, so
  (1.6) and (1.7) say nothing there.
- The cryptographic application of the paper (Section 3 onwards: isogeny graphs, random reducibility of ECDLP)
  is not formalized.

## How it is proved

- `Bridge.lean`: the axiom + the symmetry ρ ↦ 1 − ρ̄ of the zero sets ⇒ all nontrivial zeros of ζ and of every
  primitive L(s,χ) are on the critical line.
- `PsiChi1/` (the hard step): ψ(x,χ) ≪ √x·log x·log(xq) uniformly in q — Weil's explicit formula (vendored Zeta23)
  at a smooth cut-off of width δ = x^(−1/2), the zero sum bounded with the q-uniform local zero count
  N_χ(t,t+1) ≤ A₀·log(q(|t|+3)), de-smoothing by the trivial bound. `PsiZeta/`: the same for ζ.
- `CharSum/`: primitive → every non-principal character, ψ → θ → Σ_{p≤x} χ(p) by Abel summation. `PrimeLi/`: π − li.
- `Glue/`: λ_χ = 2·Re Σ_{p≤x} χ̃(p), |S_x| = 2π(x) − 2·#{p ≤ x : p | q}, ω(q) ≤ log₂ q ⇒ (1.5), (1.6).
- `Spectral/`: Fourier analysis on (ℤ/qℤ)*, spectrum of A. `Mixing/`, `Mixing2/`: random walks, Lemma 2.1 for Γ_x.
- `Asymp/`: (1.7). `AsympCor/`: Corollary 1.3. `Extras/`: diameter, generation, quotients.
- `CB/`: the smoothed explicit formula (test function, Fourier side, Γ-term, zero sums), taken from the
  companion project chebyshev-bias.
- `Sanity/`: sanity lemmas for the definitions and statements.

## Prior and parallel work

Public sources, searched 2026-11-30, 03:30–03:52 UTC: GitHub repositories and code search,
google-deepmind/formal-conjectures (files and pull requests), the Lean Zulip and X through web search,
arXiv. A private or unindexed repository cannot be ruled out.

| who | what | date (2026) | relation to this project |
|---|---|---|---|
| senamakel/conjectures-lean, `conjectures/psi-grh` | ψ(x, χ) ≤ C·√x·log x·log(qx) under GRH for all characters, and forms for arithmetic progressions (GPL-3.0) | 26 Nov | **first** for the analytic core `psiChiPrimitive` |
| hhh2210/rh-grh-consequences (21–23 Nov), HaveMindHive/rh-consequences (27 Nov), Kochimata-Sanae/grh-unconditional (29 Nov), HaveMindHive/schoenfeld-lean and google-deepmind/cryptids (date not recorded) | ψ(x) − x and π(x) − li(x) under RH (cryptids: the ψ bound) | 21–29 Nov | **first** for `psiZeta` and `prime_counting_li` |
| senamakel/conjectures-lean (`bach-*-grh`), HaveMindHive/bach-sharp-stepA | (ℤ/qℤ)* is generated by small integers under GRH (Bach-type) | 28 Nov (HaveMindHive; senamakel not recorded) | **first** for generation by small integers; `jmv_generation` is a by-product here |
| isogeny-labs/crypto, `research/conductor_gap_cm_pairs_20261010/lean/TransferBound.lean` | a different Jao–Miller–Venkatesan paper; no GRH, no expander | — | different theorem |
| TauCetiProject/TauCetiRoadmap `ExpanderGraphs/Suggested.lean`, TauCeti PR #49170 | "expansion bounds the diameter" for general graphs; no primes, no GRH | 29 Nov | different theorem |
| brysontang/lean-expander-graphs, jtraverso/expander-spectral, sjh227/LeanExpanderGraph, celioboulay/expander-graphs | general expander-graph libraries | 27 Nov, 20 Oct, 13 Nov, not recorded | none of this project's theorems |

No formalization of Jao–Miller–Venkatesan Theorem 1.1, of its eigenvalue bounds, of Corollary 1.3, of the
diameter bound, or of `prime_character_sum` was found in any proof assistant. A code search for the
arXiv number 0811.0647 finds only bibliographies. google-deepmind/formal-conjectures has no file or pull
request on expanders under GRH.

No GPL-licensed code is used: the lines of `JMVExpander/` were compared with senamakel/conjectures-lean
(GPL-3.0); the only long lines in common are one-line Mathlib idioms and the two lines of the grh-lean
statement (Apache-2.0).

## Names and layout

- `JMVExpander/Main.lean`: the headline theorems. `JMVExpander/Upstream.lean`: the axiom.
  `JMVExpander/Defs.lean` and `JMVExpander/Extras/Statements.lean`: the definitions the statements use.
  `JMVExpander.lean`: root of the library.
- The project's own declarations are in the namespace `JMV`, with two exceptions. The axiom and its
  definition keep upstream's names in the root namespace (`LFunction_ne_zero_of_half_lt_re`,
  `DirichletLNonvanishingRightOfHalf`), so this library cannot be imported next to grh-lean as it is. The
  files under `JMVExpander/CB/` come from the companion project chebyshev-bias and declare their names
  in the namespace `ChebyshevBias`, so this library cannot be imported next to chebyshev-bias either.
- `vendor/zeta23` is a subset of Zeta23 (anthropics/formal-math, Apache-2.0), ported to this Lean and
  Mathlib: the 107 files this project builds, out of 316; see `vendor/zeta23/README.md` and `NOTICE`. It
  supplies Weil's explicit formula and zero counting. It keeps upstream's names, many of them in the
  root namespace, so importing this library next to upstream Zeta23 or PrimeNumberTheoremAnd gives name
  clashes.
- 49 Lean files of the project (about 7,800 lines) and the 107 vendored files.

## Verification

Build, from a fresh clone (the toolchain in `lean-toolchain` is installed by
[elan](https://github.com/leanprover/elan)):

```
lake exe cache get
lake build
```

`lake exe cache get` downloads the compiled Mathlib; `lake build` then compiles this repository's 156
Lean files (49 of the project, 107 vendored). With little memory, limit the number of threads, for
example `LEAN_NUM_THREADS=3 lake build`.

Result of exactly these two commands on a copy of this tree with no `.lake` directory, on
2026-11-30 (Linux x86_64, 16 cores, 62 GB; Lean 4.36.0, commit `611c117bfaf7`; Lake 5.0.0; Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` from the cache, 9117 files, none compiled from source):

```
Build completed successfully (18562 jobs).
```

Exit code 0 after 437 s. All 156 files were compiled, with no error and no `sorry` warning.

`JMVExpander/Main.lean` ends with `#print axioms` for the headline theorems, so the build prints
them. The output of that build, unedited:

```
info: JMVExpander/Main.lean:153:0: 'JMV.jmv_theorem_1_1' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:154:0: 'JMV.jmv_theorem_1_1_operator' depends on axioms: [LFunction_ne_zero_of_half_lt_re,
 propext,
 Classical.choice,
 Quot.sound]
info: JMVExpander/Main.lean:155:0: 'JMV.jmv_theorem_1_1_seven' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:156:0: 'JMV.jmv_corollary_1_3' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:157:0: 'JMV.jmv_lemma_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:158:0: 'JMV.spectrum_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:159:0: 'JMV.adj_character' depends on axioms: [propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:160:0: 'JMV.eigenvalue_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:161:0: 'JMV.prime_character_sum' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:162:0: 'JMV.prime_counting_li' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:163:0: 'JMV.psiChiPrimitive' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:164:0: 'JMV.psiZeta' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:165:0: 'JMV.jmv_diameter' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:166:0: 'JMV.jmv_generation' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:167:0: 'JMV.jmv_quotient_bound' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:168:0: 'JMV.jmv_quotient_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:169:0: 'JMV.jmv_quotient_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
info: JMVExpander/Main.lean:170:0: 'JMV.jmv_quotient_gap' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
```

`propext`, `Classical.choice` and `Quot.sound` are Lean's three standard axioms.
`LFunction_ne_zero_of_half_lt_re` is the axiom of this project (see "What is assumed"). `sorryAx` does
not occur anywhere in the build output.

Further checks made on the same build (the check scripts are not part of this repository):

- **Axioms in the whole environment.** A scan of every declaration of the 156 modules (4620 constants,
  3927 of them theorems) finds one axiom declared by this repository: `LFunction_ne_zero_of_half_lt_re`
  in `JMVExpander.Upstream`. `opaque`, `partial`, `unsafe` and `implemented_by` occur only in the tactic
  code of the vendored `linear_combination'` (`Zeta23/Compat/LinearCombinationPrime.lean`,
  `Zeta23/FromPNTPlus/Tactic/AdditiveCombination.lean`). A tactic only produces proof terms, which the
  kernel then checks.
- **Statements.** The headline theorems were typed out again in separate files, once as they stand in
  this README and once with every cast written out and no namespace opened (so every name is
  Mathlib's or carries its full `JMV.` prefix). Each was accepted as the type of its theorem.
- **Name shadowing.** A scan of the 2982 named constants of the 156 modules for names that end in
  a name declared outside this repository (a way to hide a Mathlib name inside a namespace) finds 14.
  Twelve are theorems; the two definitions are `W1.deriv` and `CS.deriv` in the vendored code. No
  definition used in a headline statement is among them.
- **Kernel replay.** `leanchecker` (the kernel re-check shipped with the toolchain), one module per
  process: 147 of the 156 modules pass directly. On the other nine (`JMVExpander`, `Zeta23.Assembly`,
  `Zeta23.Defs`, `Zeta23.ExplicitFormula`, `Zeta23.GammaFacts`, `Zeta23.Hypotheses`, `Zeta23.LinAlg`,
  `Zeta23.Statement`, `Zeta23.Tail`: the modules whose name is also the prefix of other module names)
  the tool itself crashes with exit code 139. Each of those nine files was compiled again from the same
  source under a fresh module name and replayed: 9 of 9 pass. So all 156 modules replay in the kernel.
  Negative control: a module name that does not exist gives exit code 1.
- **Before packaging.** An independent review of the sources as they were before packaging replayed
  155 of 155 modules in the kernel and compared the definitions and statements with the paper.
  Packaging then changed: comments and file headers, the root file `JMVExpander.lean` (new, hence 156),
  the package name in `lake-manifest.json`, the library glob in `lakefile.toml`, two more
  `#print axioms` lines in `Main.lean`, and the name `JMV.Spectral.fourier`, now `JMV.Spectral.charFourier`
  (with the lemma names built from it). No theorem statement changed. The results above are from
  the tree after these changes.

Not checked here:

- The proof in lsernau/grh-lean of the statement taken as an axiom is not built or replayed by this
  repository (see "What is assumed").
- Mathlib is taken compiled from its cache, not rebuilt.
- That the Lean statements say what the paper says rests on the definitions and reading notes above and
  on the comparison mentioned under "Before packaging". It is a matter of reading, not of machine checking.

## Licence

Apache License 2.0, see `LICENSE`. `NOTICE` lists the works this repository includes or derives from
(Zeta23, PrimeNumberTheoremAnd, Mathlib, chebyshev-bias, grh-lean) and what was changed.
