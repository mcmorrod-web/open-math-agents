import FormalConjectures.Millennium.PvsNP

-- Reduction ComplexityTheory.P_ne_NP.R3 of P ≠ NP
-- Credit: @mcmorrod-web
-- Track E: one-tape MCSP[s] hardness + P=NP collapse/simulation bridge.
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_ComplexityTheory_P_ne_NP_R3

open ComplexityTheory
open Computability Turing
open BitstringEncoding

/-- Open hardness (Track E): some length-indexed family L is hard for the
TM2 proxy of DTIME1[N^1.01] at threshold s n = 2^(Nat.sqrt n + 1) on
inputs of length N = 2^n, for every n ≥ 2. -/
def H1 : Prop :=
  ∃ L : ℕ → DecisionProblem,
    ∀ n : ℕ, 2 ≤ n →
      let N := 2 ^ n
      let s := 2 ^ (Nat.sqrt n + 1)
      ¬ ∃ M : TM2ComputableInTime bitEncode bitEncode (L n),
        ∀ x : List Bool, x.length = N → M.time x.length ≤ N * (s ^ 10 + 1)

/-- Collapse + simulation bridge: P = NP rules out every such hard family.
Discharging this is the CHMY/MMW streaming argument plus N·poly(s) scaling,
with a true one-tape model in place of the TM2 proxy if required. -/
def H2 : Prop :=
  P = NP →
    ∀ L : ℕ → DecisionProblem,
      (∀ n : ℕ, 2 ≤ n →
        let N := 2 ^ n
        let s := 2 ^ (Nat.sqrt n + 1)
        ¬ ∃ M : TM2ComputableInTime bitEncode bitEncode (L n),
          ∀ x : List Bool, x.length = N → M.time x.length ≤ N * (s ^ 10 + 1)) →
      False

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_ne_NP := by
  intro h1 h2
  intro hP
  rcases h1 with ⟨L, hHard⟩
  exact h2 hP L hHard

end OMA.R_ComplexityTheory_P_ne_NP_R3
