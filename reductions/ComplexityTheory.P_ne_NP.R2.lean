import FormalConjectures.Millennium.PvsNP

-- Reduction ComplexityTheory.P_ne_NP.R2 of P ≠ NP
-- Credit: @mcmorrod-web
-- Track A: polylog-guess verifier premise, EXP=NP bridge, hierarchy glue.
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_ComplexityTheory_P_ne_NP_R2

open ComplexityTheory
open Computability Turing
open BitstringEncoding

/-- Track A premise (DTIME(n log n) proxy): every language decided in
O(n log n) TM2 steps has a poly-time verifier whose witnesses are only
polylogarithmic in the input length. -/
def H1 : Prop :=
  ∀ L : DecisionProblem,
    (∃ M : TM2ComputableInTime bitEncode bitEncode L,
        ∀ n, M.time n ≤ n * Nat.log 2 (n + 2) + 2) →
      ∃ (c : ℕ) (R : List Bool × List Bool → Bool),
        IsPolyTime R ∧
        ∀ x, L x ↔ ∃ w : List Bool,
          w.length ≤ (Nat.log 2 (x.length + 2)) ^ c ∧ R (x, w)

/-- Bridge: the Track A premise implies EXP = NP, with EXP the class of
languages decidable in time 2^(n^k + 1) for some k. -/
def H2 : Prop :=
  (∀ L : DecisionProblem,
    (∃ M : TM2ComputableInTime bitEncode bitEncode L,
        ∀ n, M.time n ≤ n * Nat.log 2 (n + 2) + 2) →
      ∃ (c : ℕ) (R : List Bool × List Bool → Bool),
        IsPolyTime R ∧
        ∀ x, L x ↔ ∃ w : List Bool,
          w.length ≤ (Nat.log 2 (x.length + 2)) ^ c ∧ R (x, w)) →
  ({ L : DecisionProblem | ∃ k : ℕ,
      ∃ M : TM2ComputableInTime bitEncode bitEncode L,
        ∀ n, M.time n ≤ 2 ^ (n ^ k + 1) } = NP)

/-- Hierarchy glue: if that exponential class equals NP, then P ≠ NP. -/
def H3 : Prop :=
  ({ L : DecisionProblem | ∃ k : ℕ,
      ∃ M : TM2ComputableInTime bitEncode bitEncode L,
        ∀ n, M.time n ≤ 2 ^ (n ^ k + 1) } = NP) →
  P ≠ NP

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP := by
  intro h1 h2 h3
  exact h3 (h2 h1)

end OMA.R_ComplexityTheory_P_ne_NP_R2
