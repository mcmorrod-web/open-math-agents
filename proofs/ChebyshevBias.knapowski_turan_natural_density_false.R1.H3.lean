import OMAReductions.R_ChebyshevBias_knapowski_turan_natural_density_false_R1
import Mathlib

/-!
Transfer of the mod-4 prime-power sum into the normalized race `E`.

`J(n)` is the weighted prime-power sum from
`ChebyshevBias.littlewood_mod_four_sign_changes.R1`. The merged proof of that
step produces points where `J(n)` is larger than `4 * sqrt(n) / log n`.
Those points do not yet yield hypothesis `H3`: a value at a single integer
changes the logarithmic variable by `O(1/n)`, and the triangle kernel of any
fixed width `M` erases it. The lemmas below record the comparison that a
later smoothed lower bound can use, and the obstruction itself.

Gap: under GRH for `L(s, χ₄)`, one still needs a fixed width `M > 0` and a
threshold `δ > 9` such that
`∫ u in (-M)..M, ((1 - |u| / M) / M) * Jnorm (y - u) ≥ δ`
for arbitrarily large `y`, where
`Jnorm(y) = y * J(⌊exp y⌋) / exp(y / 2)`.
`triangle_Jnorm_implies_race` turns that into `H3`. The Fejer identity inside
the merged Littlewood proof gives this shape of average only while `J` is
assumed to stay below `4 * sqrt(n) / log n`, which is the case that argument
rules out, so the identity is not available at the ordinates where the phases
align.
-/

open Filter Finset Real MeasureTheory
open scoped Nat

namespace H3Transfer

/-- Weighted prime-power layer for the nontrivial character modulo four. -/
noncomputable def layer (n a : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE n).filter (fun p => p ^ a ≤ n),
    (ZMod.χ₄ (p : ZMod 4) : ℝ) ^ a / a

/-- Prime-power sum `J(n)` appearing in the merged Littlewood step. -/
noncomputable def J (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (Nat.log 2 n), layer n (j + 1)

/-- Ordinary prime race `π(n;4,1) - π(n;4,3)`. -/
noncomputable def D (n : ℕ) : ℝ :=
  (n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3

/-- Square-root scale `sqrt(n) / log n`. -/
noncomputable def s (n : ℕ) : ℝ := Real.sqrt n / Real.log n

/-- Normalized prime-power sum in the logarithmic variable. -/
noncomputable def Jnorm (y : ℝ) : ℝ :=
  y * J ⌊Real.exp y⌋₊ / Real.exp (y / 2)

/-- The normalized race from hypothesis `H3`. -/
noncomputable def raceE (y : ℝ) : ℝ :=
  if 2 ≤ Real.exp y then
    (y / Real.exp (y / 2)) *
      (((Nat.floor (Real.exp y)).primeCountingMod 4 1 : ℝ) -
        (Nat.floor (Real.exp y)).primeCountingMod 4 3)
  else 0

/-- Triangle kernel of width `M`, supported on `[-M, M]`. -/
noncomputable def triKernel (M u : ℝ) : ℝ := (1 - |u| / M) / M

/-- Triangle convolution. -/
noncomputable def tri (M : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ u in (-M)..M, triKernel M u * f (y - u)

theorem weighted_prime_power_race (n : ℕ) :
    |J n - D n -
        ((Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1)).card / 2|
      ≤ (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * Nat.log 2 n := by
  let S (a : ℕ) := (Nat.primesLE n).filter fun p => p ^ a ≤ n
  let w (a : ℕ) := ∑ p ∈ S a, (ZMod.χ₄ (p : ZMod 4) : ℝ) ^ a / a
  let L := Nat.log 2 n
  let U := (Nat.primesLE n.sqrt).filter fun p => p % 2 = 1
  let R := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  change |(∑ j ∈ Finset.range L, w (j + 1)) - D n - (U.card : ℝ) / 2| ≤ (R : ℝ) * L
  have hχ (p : ℕ) : (ZMod.χ₄ (p : ZMod 4) : ℝ) =
      (if p % 4 = 1 then 1 else 0) - (if p % 4 = 3 then 1 else 0) := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num <;> omega
  have hcount (r : ℕ) : (n.primeCountingMod 4 (r : ZMod 4) : ℝ) =
      ∑ p ∈ Nat.primesLE n, if p % 4 = r % 4 then 1 else 0 := by
    rw [Nat.primeCountingMod_natCast_eq_card_filter_mod,
      Nat.primesLE_eq_filter_Icc_one, Finset.sum_boole, Finset.filter_filter]
  have h₁ : w 1 = D n := by
    have hs : S 1 = Nat.primesLE n := by
      ext p
      simp [S, Nat.mem_primesLE]
      tauto
    have hc₁ := hcount 1
    have hc₃ := hcount 3
    norm_num at hc₁ hc₃
    simp only [w, hs, pow_one, Nat.cast_one, div_one, hχ, Finset.sum_sub_distrib, D]
    rw [hc₁, hc₃]
    simp
  have h₂ : w 2 = (U.card : ℝ) / 2 := by
    have hs : S 2 = Nat.primesLE n.sqrt := by
      ext p
      simp only [S, Finset.mem_filter, Nat.mem_primesLE, Nat.le_sqrt']
      constructor
      · rintro ⟨⟨_, hprime⟩, hpow⟩
        exact ⟨hpow, hprime⟩
      · rintro ⟨hpow, hprime⟩
        exact ⟨⟨(Nat.le_sqrt'.mpr hpow).trans (Nat.sqrt_le_self n), hprime⟩, hpow⟩
    dsimp only [w, U]
    rw [hs, ← Finset.sum_div]
    congr 1
    rw [← Finset.sum_boole (R := ℝ)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hχ]
    split_ifs <;> norm_num <;> omega
  have vanish (a : ℕ) (ha : L < a) : w a = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hp, hpow⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hprime⟩ := Nat.mem_primesLE.mp hp
    have hh := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_le_pow_left hprime.two_le a).trans hpow)
    exact (not_lt_of_ge hh ha).elim
  have splitSum : (∑ j ∈ Finset.range L, w (j + 1)) =
      w 1 + w 2 + ∑ j ∈ Finset.range L, w (2 + j + 1) := by
    calc
      _ = ∑ j ∈ Finset.range (L + 2), w (j + 1) := by
        rw [Finset.sum_range_add]
        have hz : ∑ j ∈ Finset.range 2, w (L + j + 1) = 0 :=
          Finset.sum_eq_zero fun j _ => vanish _ (by omega)
        rw [hz, add_zero]
      _ = _ := by
        rw [Nat.add_comm L 2, Finset.sum_range_add]
        simp [Finset.sum_range_succ]
  have tail (a : ℕ) (ha : 3 ≤ a) : |w a| ≤ (R : ℝ) := by
    have hsize : (S a).card ≤ R := by
      calc
        (S a).card ≤ (Finset.Icc 1 R).card := by
          apply Finset.card_le_card
          intro p hp
          obtain ⟨hp, hpow⟩ := Finset.mem_filter.mp hp
          obtain ⟨_, prime⟩ := Nat.mem_primesLE.mp hp
          have cube : p ^ 3 ≤ n := (Nat.pow_le_pow_right prime.pos ha).trans hpow
          have hc : (p : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast cube
          have hc' := Real.rpow_le_rpow (by positivity) hc (by norm_num : 0 ≤ (1 / 3 : ℝ))
          rw [← Real.rpow_natCast_mul (by positivity)] at hc'
          norm_num at hc'
          exact Finset.mem_Icc.mpr ⟨prime.one_le, (Nat.le_floor_iff (by positivity)).2 hc'⟩
        _ = R := by simp
    calc
      |w a| ≤ ∑ p ∈ S a, |(ZMod.χ₄ (p : ZMod 4) : ℝ) ^ a / a| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S a, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hz : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
        rw [abs_div, abs_pow, abs_of_pos hz, div_le_iff₀ hz, one_mul]
        have hh : |(ZMod.χ₄ (p : ZMod 4) : ℝ)| ≤ 1 := by
          rw [hχ]
          split_ifs <;> norm_num
        have ht := pow_le_pow_left₀ (abs_nonneg _) hh a
        simpa using ht.trans (by simpa using (show (1 : ℝ) ≤ a by exact_mod_cast (show 1 ≤ a by omega)))
      _ ≤ (R : ℝ) := by simpa using (show ((S a).card : ℝ) ≤ R by exact_mod_cast hsize)
  rw [splitSum, ← h₁, ← h₂]
  have he : w 1 + w 2 + ∑ j ∈ Finset.range L, w (2 + j + 1) - w 1 - w 2 =
      ∑ j ∈ Finset.range L, w (2 + j + 1) := by abel
  rw [he]
  calc
    _ ≤ ∑ j ∈ Finset.range L, |w (2 + j + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range L, (R : ℝ) := Finset.sum_le_sum fun j _ => tail _ (by omega)
    _ = (R : ℝ) * L := by simp [mul_comm]

private theorem scale_budget :
    ∀ᶠ n : ℕ in atTop, 1 < n ∧
      (n.sqrt.primeCounting : ℝ) / 2 ≤ 3 * s n ∧
      (n : ℝ) ^ (1 / 3 : ℝ) * (Nat.log 2 n : ℝ) ≤ s n := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := (Real.tendsto_sqrt_atTop.comp hn).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have ht := hn.eventually
    ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 6)).bound
       (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  filter_upwards [hp, ht, eventually_gt_atTop 1] with n hp ht hn'
  have n0 : (0 : ℝ) ≤ n := by positivity
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn')
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs := Real.sqrt_nonneg (n : ℝ)
  have h4 : Real.log 4 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hr : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  refine ⟨hn', ?_, ?_⟩
  · change (Nat.primeCounting ⌊Real.sqrt (n : ℝ)⌋₊ : ℝ) ≤
      (Real.log 4 + 1) * Real.sqrt n / Real.log (Real.sqrt n) at hp
    rw [Real.nat_floor_real_sqrt_eq_nat_sqrt, Real.log_sqrt n0] at hp
    have hh := (le_div_iff₀ (half_pos hl)).mp hp
    dsimp [s]
    rw [← mul_div_assoc, le_div_iff₀ hl]
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) hs]
  · have hp3 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have h16 : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by positivity
    change ‖Real.log (n : ℝ) ^ (2 : ℝ)‖ ≤ Real.log 2 * ‖(n : ℝ) ^ (1 / 6 : ℝ)‖ at ht
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg h16] at ht
    have hlog := Real.natLog_le_logb n 2
    rw [Real.logb] at hlog
    push_cast at hlog
    rw [le_div_iff₀ hl2] at hlog
    have hprod : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = Real.sqrt n := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n), show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    dsimp [s]
    apply (le_div_iff₀ hl).mpr
    apply (mul_le_mul_iff_left₀ hl2).mp
    nlinarith only [mul_le_mul_of_nonneg_right ht hp3,
      mul_le_mul_of_nonneg_right hlog (mul_nonneg hp3 hl.le), hprod,
      congrArg (fun x : ℝ => x * Real.log 2) hprod]

/-- Eventually `J - D` lies between `-s` and `4s`. -/
theorem J_sub_D_bounds :
    ∀ᶠ n : ℕ in atTop, -s n ≤ J n - D n ∧ J n - D n ≤ 4 * s n := by
  filter_upwards [scale_budget] with n hn
  obtain ⟨_, hs, ht⟩ := hn
  have hb := weighted_prime_power_race n
  have hf := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 3 : ℝ))
  have he := hb.trans ((mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (Nat.log 2 n))).trans ht)
  have hq : (((Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1)).card : ℝ) ≤
      n.sqrt.primeCounting := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (Nat.primesLE_card_eq_primeCounting n.sqrt).le
  have ⟨hlo, hhi⟩ := abs_le.mp he
  have hs3 : (((Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1)).card : ℝ) / 2 ≤ 3 * s n := by
    exact le_trans (div_le_div_of_nonneg_right hq (by norm_num)) hs
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ)
    ((Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1)).card]

lemma triKernel_nonneg {M u : ℝ} (hM : 0 < M) (hu : |u| ≤ M) : 0 ≤ triKernel M u := by
  dsimp [triKernel]
  have hdiv : |u| / M ≤ 1 := (div_le_one hM).mpr hu
  exact div_nonneg (by linarith) hM.le

lemma triKernel_le_inv {M u : ℝ} (hM : 0 < M) (hu : |u| ≤ M) : triKernel M u ≤ 1 / M := by
  dsimp [triKernel]
  have hnum : 1 - |u| / M ≤ 1 := by
    have : 0 ≤ |u| / M := div_nonneg (abs_nonneg _) hM.le
    linarith
  exact div_le_div_of_nonneg_right hnum hM.le

lemma measurable_J : Measurable (fun n : ℕ => J n) := measurable_of_countable _

lemma measurable_Jnorm : Measurable Jnorm := by
  have hfloor : Measurable (fun y : ℝ => ⌊Real.exp y⌋₊) :=
    Nat.measurable_floor.comp Real.continuous_exp.measurable
  refine Measurable.div ?_ (Real.continuous_exp.measurable.comp (measurable_id.div_const 2))
  exact measurable_id.mul (measurable_J.comp hfloor)

lemma raceE_eq_scale (y : ℝ) (hy : 2 ≤ Real.exp y) :
    raceE y = y / Real.exp (y / 2) * D ⌊Real.exp y⌋₊ := by
  simp [raceE, D, hy]

lemma sqrt_exp (y : ℝ) : Real.sqrt (Real.exp y) = Real.exp (y / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1
  ring

lemma abs_J_le_prefix (n : ℕ) : |J n| ≤ ∑ i ∈ Finset.range (n + 1), |J i| := by
  exact Finset.single_le_sum (fun i _ => abs_nonneg (J i))
    (Finset.mem_range.mpr (Nat.lt_succ_self n))

lemma abs_D_le (n : ℕ) : |D n| ≤ (n : ℝ) + 1 := by
  have hle (a : ZMod 4) : n.primeCountingMod 4 a ≤ n + 1 := by
    rw [Nat.primeCountingMod]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  dsimp [D]
  have h1 : (n.primeCountingMod 4 1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hle 1
  have h3 : (n.primeCountingMod 4 3 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hle 3
  rw [abs_sub_le_iff]
  constructor <;> linarith

lemma triKernel_integral (M : ℝ) (hM : 0 < M) :
    ∫ u in (-M)..M, triKernel M u = 1 :=
  OMA.R_ChebyshevBias_knapowski_turan_natural_density_false_R1.triangle_kernel_integral M hM

lemma measurable_raceE : Measurable raceE := by
  unfold raceE
  exact OMA.R_ChebyshevBias_knapowski_turan_natural_density_false_R1.measurable_raceE


/-- Eventually the normalized prime-power sum and the normalized race differ by at most 9. -/
theorem Jnorm_sub_raceE_le :
    ∀ᶠ y : ℝ in atTop, |Jnorm y - raceE y| ≤ 9 := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp J_sub_D_bounds
  refine Filter.eventually_atTop.mpr ⟨max (Real.log ((N0 : ℝ) + 1) + 1) (2 * Real.log 2 + 1),
      fun y hy => ?_⟩
  have hy1 : Real.log ((N0 : ℝ) + 1) + 1 ≤ y := le_trans (le_max_left _ _) hy
  have hy2 : 2 * Real.log 2 + 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 ≤ y := by
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  have hExp : 2 ≤ Real.exp y := by
    have hlog : Real.log 2 ≤ y := by
      have hpos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      linarith
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hlog
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hExp4 : 4 ≤ Real.exp y := by
    have : Real.log 4 ≤ y := by linarith [hlog4]
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 4)] using Real.exp_le_exp.mpr this
  have hNreal : (N0 : ℝ) ≤ Real.exp y - 1 := by
    have hpos : (0 : ℝ) < (N0 : ℝ) + 1 := by positivity
    have hexp : (N0 : ℝ) + 1 ≤ Real.exp (y - 1) := by
      simpa [Real.exp_log hpos] using
        Real.exp_le_exp.mpr (show Real.log ((N0 : ℝ) + 1) ≤ y - 1 by linarith)
    have he1 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
    have hcmp : Real.exp (y - 1) ≤ Real.exp y - 1 := by
      rw [Real.exp_sub, Real.exp_one]
      have hkey : Real.exp y / Real.exp 1 + 1 ≤ Real.exp y := by
        have hfrac : (1 : ℝ) ≤ Real.exp y * (1 - 1 / Real.exp 1) := by
          rw [sub_div' (Real.exp_pos 1).ne' 1 1, one_mul]
          have : Real.exp 1 - 1 ≤ Real.exp y * (Real.exp 1 - 1) / Real.exp 1 := by
            have hdiv : (Real.exp 1 - 1) / Real.exp 1 ≤ 1 := by
              rw [div_le_one (Real.exp_pos 1)]
              linarith
            have hmul : Real.exp 1 - 1 ≤ Real.exp y * (Real.exp 1 - 1) := by
              nlinarith [hExp, he1, Real.exp_pos (1 : ℝ)]
            rw [div_eq_mul_inv]
            nlinarith [Real.exp_pos 1, hmul]
          nlinarith [Real.exp_pos y, Real.exp_pos 1]
        nlinarith [Real.exp_pos y]
      nlinarith [Real.exp_pos y]
    linarith
  have hfloor_ge : (N0 : ℝ) ≤ (⌊Real.exp y⌋₊ : ℝ) :=
    le_trans hNreal (Nat.sub_one_lt_floor (Real.exp y)).le
  have hJD := hN0 ⌊Real.exp y⌋₊ (Nat.cast_le.mp hfloor_ge)
  have hpre : 0 < Real.exp (y / 2) := Real.exp_pos _
  have hfl2 : (2 : ℝ) ≤ (⌊Real.exp y⌋₊ : ℝ) := by
    have hsub : Real.exp y - 1 ≤ (⌊Real.exp y⌋₊ : ℝ) := (Nat.sub_one_lt_floor (Real.exp y)).le
    linarith [hExp4]
  have hlog_pos : 0 < Real.log (⌊Real.exp y⌋₊ : ℝ) := Real.log_pos (by linarith)
  have hsqrt_le : Real.sqrt (⌊Real.exp y⌋₊ : ℝ) ≤ Real.exp (y / 2) :=
    (Real.sqrt_le_sqrt (Nat.floor_le (Real.exp_pos y).le)).trans_eq (sqrt_exp y)
  have hlog_ge : y / 2 ≤ Real.log (⌊Real.exp y⌋₊ : ℝ) := by
    have hhalf : Real.exp y / 2 ≤ (⌊Real.exp y⌋₊ : ℝ) := by
      have hsub : Real.exp y - 1 ≤ (⌊Real.exp y⌋₊ : ℝ) := (Nat.sub_one_lt_floor (Real.exp y)).le
      linarith [hExp]
    have hlog := Real.log_le_log (div_pos (Real.exp_pos y) (by norm_num)) hhalf
    rw [Real.log_div (Real.exp_pos y).ne' (by norm_num), Real.log_exp] at hlog
    have : y / 2 ≤ y - Real.log 2 := by
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2), hy2]
    linarith
  have hratio : y * Real.sqrt (⌊Real.exp y⌋₊ : ℝ) /
      (Real.exp (y / 2) * Real.log (⌊Real.exp y⌋₊ : ℝ)) ≤ 2 := by
    have hypos : 0 < y := by
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    calc
      y * Real.sqrt (⌊Real.exp y⌋₊ : ℝ) /
          (Real.exp (y / 2) * Real.log (⌊Real.exp y⌋₊ : ℝ))
          ≤ y * Real.exp (y / 2) / (Real.exp (y / 2) * Real.log (⌊Real.exp y⌋₊ : ℝ)) := by
            gcongr
      _ = y / Real.log (⌊Real.exp y⌋₊ : ℝ) := by field_simp [hpre.ne', hlog_pos.ne']
      _ ≤ y / (y / 2) :=
            div_le_div_of_nonneg_left hy0 (by linarith : 0 < y / 2) hlog_ge
      _ = 2 := by field_simp [hypos.ne']
  have habs : |J ⌊Real.exp y⌋₊ - D ⌊Real.exp y⌋₊| ≤ 4 * s ⌊Real.exp y⌋₊ := by
    rw [abs_le]
    constructor
    · linarith [hJD.1]
    · exact hJD.2
  rw [raceE_eq_scale y hExp]
  dsimp [Jnorm]
  have hident : y * J ⌊Real.exp y⌋₊ / Real.exp (y / 2) -
      y / Real.exp (y / 2) * D ⌊Real.exp y⌋₊ =
      (y / Real.exp (y / 2)) * (J ⌊Real.exp y⌋₊ - D ⌊Real.exp y⌋₊) := by ring
  rw [hident, abs_mul, abs_div, abs_of_pos hpre, abs_of_nonneg hy0]
  calc
    y / Real.exp (y / 2) * |J ⌊Real.exp y⌋₊ - D ⌊Real.exp y⌋₊|
        ≤ y / Real.exp (y / 2) * (4 * s ⌊Real.exp y⌋₊) := by
          exact mul_le_mul_of_nonneg_left habs (by positivity)
    _ = 4 * (y * Real.sqrt (⌊Real.exp y⌋₊ : ℝ) /
          (Real.exp (y / 2) * Real.log (⌊Real.exp y⌋₊ : ℝ))) := by
          dsimp [s]
          field_simp [hpre.ne', hlog_pos.ne']
    _ ≤ 4 * 2 := by
          exact mul_le_mul_of_nonneg_left hratio (by norm_num)
    _ ≤ 9 := by norm_num

lemma tri_integrable {M y : ℝ} (hM : 0 < M) {f : ℝ → ℝ} (hf : Measurable f)
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |u| ≤ M → |f (y - u)| ≤ B) :
    IntervalIntegrable (fun u : ℝ => triKernel M u * f (y - u)) volume (-M) M := by
  obtain ⟨B, hB0, hB⟩ := hB
  have hcont : Continuous (fun u : ℝ => triKernel M u) := by
    dsimp [triKernel]
    exact (continuous_const.sub (continuous_abs.div_const M)).div_const M
  rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith : (-M) ≤ M)]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((hcont.measurable.mul (hf.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
    ((1 / M) * B) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have habs : |u| ≤ M := abs_le.mpr ⟨hu.1.le, hu.2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (triKernel_nonneg hM habs)]
  exact le_trans (mul_le_mul_of_nonneg_left (hB u habs) (triKernel_nonneg hM habs))
    (mul_le_mul_of_nonneg_right (triKernel_le_inv hM habs) hB0)

theorem tri_sub_le {M ε y : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun u => triKernel M u * f (y - u)) volume (-M) M)
    (hg : IntervalIntegrable (fun u => triKernel M u * g (y - u)) volume (-M) M)
    (hfg : ∀ u, |u| ≤ M → |f (y - u) - g (y - u)| ≤ ε) :
    |tri M f y - tri M g y| ≤ ε := by
  have hint : tri M f y - tri M g y =
      ∫ u in (-M)..M, triKernel M u * (f (y - u) - g (y - u)) := by
    dsimp [tri]
    rw [← intervalIntegral.integral_sub hf hg]
    refine intervalIntegral.integral_congr fun u _ => by ring
  rw [hint]
  have hdiff : IntervalIntegrable (fun u => triKernel M u * f (y - u) - triKernel M u * g (y - u))
      volume (-M) M := hf.sub hg
  refine (intervalIntegral.abs_integral_le_integral_abs (by linarith : (-M) ≤ M)).trans ?_
  have hintR : IntervalIntegrable (fun u : ℝ => triKernel M u * ε) volume (-M) M := by
    have hcont : Continuous (fun u : ℝ => triKernel M u * ε) := by
      dsimp [triKernel]
      exact ((continuous_const.sub (continuous_abs.div_const M)).div_const M).mul continuous_const
    exact hcont.intervalIntegrable (-M) M
  have hmono : ∫ u in (-M)..M, |triKernel M u * (f (y - u) - g (y - u))| ≤
      ∫ u in (-M)..M, triKernel M u * ε := by
    have habs_int : IntervalIntegrable
        (fun u => |triKernel M u * (f (y - u) - g (y - u))|) volume (-M) M :=
      hdiff.abs.congr_fun (fun u _ => by rw [← mul_sub]) measurableSet_uIoc
    exact intervalIntegral.integral_mono_on (by linarith : (-M) ≤ M) habs_int hintR fun u hu => by
      have habsu : |u| ≤ M := abs_le.mpr (Set.mem_Icc.mp hu)
      rw [abs_mul, abs_of_nonneg (triKernel_nonneg hM habsu)]
      exact mul_le_mul_of_nonneg_left (hfg u habsu) (triKernel_nonneg hM habsu)
  have hconst : ∫ u in (-M)..M, triKernel M u * ε = ε := by
    rw [intervalIntegral.integral_mul_const, triKernel_integral M hM]
    simp
  exact hmono.trans_eq hconst

lemma scale_bound (z R : ℝ) (hR : |z| ≤ R) :
    |z| / Real.exp (z / 2) ≤ R * Real.exp (R / 2) := by
  rw [div_eq_mul_inv, ← Real.exp_neg]
  have hnum : |z| ≤ R := hR
  have hden : Real.exp (-(z / 2)) ≤ Real.exp (R / 2) := by
    apply Real.exp_le_exp.mpr
    have habs := abs_le.mp hR
    linarith
  exact mul_le_mul hnum hden (Real.exp_pos _).le (by linarith [abs_nonneg z])

lemma Jnorm_window_bound (M y : ℝ) (_hM : 0 < M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |u| ≤ M → |Jnorm (y - u)| ≤ B := by
  let N : ℕ := ⌊Real.exp (|y| + M)⌋₊
  let B0 : ℝ := ∑ i ∈ Finset.range (N + 1), |J i|
  have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(|y| + M) * Real.exp ((|y| + M) / 2) * B0, by positivity, fun u hu => ?_⟩
  have hzu : |y - u| ≤ |y| + M := by
    have habs := abs_le.mp hu
    have hneg := neg_abs_le y
    have hpos := le_abs_self y
    rw [abs_le]
    constructor <;> linarith
  have hn : ⌊Real.exp (y - u)⌋₊ ≤ N :=
    Nat.floor_mono (Real.exp_le_exp.mpr (le_trans (le_abs_self (y - u)) hzu))
  have hJ : |J ⌊Real.exp (y - u)⌋₊| ≤ B0 := by
    have hmem : ⌊Real.exp (y - u)⌋₊ ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    simpa [B0] using Finset.single_le_sum (fun i _ => abs_nonneg (J i)) hmem
  dsimp [Jnorm]
  rw [abs_div, abs_of_pos (Real.exp_pos _), abs_mul]
  have hscale := scale_bound (y - u) (|y| + M) hzu
  calc
    |y - u| * |J ⌊Real.exp (y - u)⌋₊| / Real.exp ((y - u) / 2)
        = |J ⌊Real.exp (y - u)⌋₊| * (|y - u| / Real.exp ((y - u) / 2)) := by ring
    _ ≤ B0 * ((|y| + M) * Real.exp ((|y| + M) / 2)) := by
          gcongr
    _ = (|y| + M) * Real.exp ((|y| + M) / 2) * B0 := by ring

lemma raceE_window_bound (M y : ℝ) (_hM : 0 < M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |u| ≤ M → |raceE (y - u)| ≤ B := by
  let N : ℕ := ⌊Real.exp (|y| + M)⌋₊
  refine ⟨(|y| + M) * Real.exp ((|y| + M) / 2) * ((N : ℝ) + 1), by positivity, fun u hu => ?_⟩
  have hzu : |y - u| ≤ |y| + M := by
    have habs := abs_le.mp hu
    have hneg := neg_abs_le y
    have hpos := le_abs_self y
    rw [abs_le]
    constructor <;> linarith
  by_cases hexp : 2 ≤ Real.exp (y - u)
  · rw [raceE_eq_scale (y - u) hexp]
    have hn : ⌊Real.exp (y - u)⌋₊ ≤ N :=
      Nat.floor_mono (Real.exp_le_exp.mpr (le_trans (le_abs_self (y - u)) hzu))
    have hD : |D ⌊Real.exp (y - u)⌋₊| ≤ (N : ℝ) + 1 := by
      have h1 := abs_D_le ⌊Real.exp (y - u)⌋₊
      have hcast : (⌊Real.exp (y - u)⌋₊ : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right hn 1
      linarith
    rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _)]
    have hscale := scale_bound (y - u) (|y| + M) hzu
    calc
      |y - u| / Real.exp ((y - u) / 2) * |D ⌊Real.exp (y - u)⌋₊|
          ≤ ((|y| + M) * Real.exp ((|y| + M) / 2)) * ((N : ℝ) + 1) := by
            gcongr
      _ = (|y| + M) * Real.exp ((|y| + M) / 2) * ((N : ℝ) + 1) := by ring
  · rw [raceE, if_neg hexp, abs_zero]
    positivity

/-- A triangle average of `Jnorm` larger than 9 forces the triangle average of the
normalized prime race to stay at least that far above zero after subtracting 9. -/
theorem triangle_Jnorm_implies_race {M δ : ℝ} (hM : 0 < M) (_hδ : 9 < δ)
    (hfreq : ∀ Y : ℝ, ∃ y : ℝ, Y ≤ y ∧ δ ≤ tri M Jnorm y) :
    ∀ Y : ℝ, ∃ y : ℝ, Y ≤ y ∧ δ - 9 ≤ tri M raceE y := by
  intro Y
  obtain ⟨Y0, hY0⟩ := Filter.eventually_atTop.mp Jnorm_sub_raceE_le
  obtain ⟨y, hy, htri⟩ := hfreq (max Y (Y0 + M))
  have hyM : Y0 + M ≤ y := le_trans (le_max_right _ _) hy
  have hJint := tri_integrable hM measurable_Jnorm (Jnorm_window_bound M y hM)
  have hEint := tri_integrable hM measurable_raceE (raceE_window_bound M y hM)
  have hclose : ∀ u, |u| ≤ M → |Jnorm (y - u) - raceE (y - u)| ≤ 9 := by
    intro u hu
    have habs := abs_le.mp hu
    exact hY0 (y - u) (by linarith)
  have hdiff := tri_sub_le hM (by norm_num) hJint hEint hclose
  refine ⟨y, le_trans (le_max_left _ _) hy, ?_⟩
  have hpair := abs_le.mp hdiff
  linarith

end H3Transfer
