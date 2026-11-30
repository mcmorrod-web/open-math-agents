import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1
import Mathlib

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R4


noncomputable section

open MvPolynomial Finset

variable {K : Type} [Field K] [NeZero (2 : K)]

private def quad (b : Fin 10 → K) : MvPolynomial (Fin 9) K :=
  ∑ i : Fin 9, C (b (Fin.castSucc i)) * X i ^ 2 + C (b (Fin.last 9))

private lemma single_ne_zero {n : ℕ} (i : Fin n) {k : ℕ} (hk : k ≠ 0) :
    (Finsupp.single i k : Fin n →₀ ℕ) ≠ 0 := by
  intro h
  have := DFunLike.congr_fun h i
  simp [Finsupp.single_eq_same] at this
  exact hk this

private lemma coeff_sq_vanishes {n : ℕ} {f : MvPolynomial (Fin n) K}
    (hf : f.totalDegree ≤ 1) (i : Fin n) : f.coeff (Finsupp.single i 2) = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  have hs : (Finsupp.single i 2).sum (fun _ e => e) = 2 := by simp [Finsupp.sum_single_index]
  have hlt : f.totalDegree < 2 := by omega
  simpa [hs, Finsupp.sum] using hlt

private lemma exponentSum_le_one_shape {n : ℕ} {m : Fin n →₀ ℕ}
    (hm : m.sum (fun _ e => e) ≤ 1) : m = 0 ∨ ∃ i : Fin n, m = Finsupp.single i 1 := by
  classical
  by_cases h0 : m = 0
  · exact Or.inl h0
  · right
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h0
    have hsum : m.sum (fun _ e => e) = ∑ a ∈ m.support, m a := rfl
    have hi_le : m i ≤ ∑ a ∈ m.support, m a :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    have hi_pos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hi1 : m i = 1 := by omega
    refine ⟨i, ?_⟩
    ext j
    by_cases hji : j = i
    · simp [hji, hi1, Finsupp.single_eq_same]
    · have hj0 : m j = 0 := by
        by_contra hj
        have hjmem : j ∈ m.support := Finsupp.mem_support_iff.mpr hj
        have herase : j ∈ m.support.erase i := Finset.mem_erase.mpr ⟨hji, hjmem⟩
        have hle : m j ≤ ∑ a ∈ m.support.erase i, m a :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) herase
        have hadd : m i + ∑ a ∈ m.support.erase i, m a = ∑ a ∈ m.support, m a :=
          Finset.add_sum_erase _ (fun a => m a) hi
        have hjpos : 0 < m j := Nat.pos_of_ne_zero hj
        omega
      simp [hj0, Finsupp.single_eq_of_ne hji]

private lemma coeff_quad_sq (b : Fin 10 → K) (i : Fin 9) :
    (quad b).coeff (Finsupp.single i 2) = b (Fin.castSucc i) := by
  classical
  unfold quad
  rw [coeff_add, coeff_sum]
  have hC : coeff (Finsupp.single i 2) (C (b (Fin.last 9))) = 0 :=
    coeff_C_of_ne_zero (single_ne_zero i (by decide)) _
  rw [hC, add_zero]
  rw [Finset.sum_eq_single i]
  · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  · intro t _ hti
    rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
    intro h
    exact hti (Finsupp.single_left_injective (by decide : (2 : ℕ) ≠ 0) h)
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma coeff_quad_cross (b : Fin 10 → K) {i j : Fin 9} (hij : i ≠ j) :
    (quad b).coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 := by
  classical
  unfold quad
  rw [coeff_add, coeff_sum]
  have hne0 : (Finsupp.single i 1 + Finsupp.single j 1 : Fin 9 →₀ ℕ) ≠ 0 := by
    intro h
    have := DFunLike.congr_fun h i
    simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at this
  rw [coeff_C_of_ne_zero hne0, add_zero]
  apply Finset.sum_eq_zero
  intro t _
  rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
  intro h
  by_cases hti : t = i
  · have hi := DFunLike.congr_fun h i
    rw [hti, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij] at hi
    exact absurd hi (by decide : (2 : ℕ) ≠ 1)
  · have hi := DFunLike.congr_fun h i
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hti), Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij] at hi
    exact absurd hi (by decide : (0 : ℕ) ≠ 1)

private lemma sum_cross {n : ℕ} (i j : Fin n) :
    (Finsupp.single i 1 + Finsupp.single j 1 : Fin n →₀ ℕ).sum (fun _ e => e) = 2 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  simp [Finsupp.sum_single_index]

private lemma mul_coeff_sq {n : ℕ} {f g : MvPolynomial (Fin n) K}
    (hf : f.totalDegree ≤ 1) (hg : g.totalDegree ≤ 1) (i : Fin n) :
    (f * g).coeff (Finsupp.single i 2) =
      f.coeff (Finsupp.single i 1) * g.coeff (Finsupp.single i 1) := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.antidiagonal_eq_image]
  have hinj : Set.InjOn (fun k : ℕ => (k, 2 - k)) (Finset.range 3) := by
    intro a _ b _ h
    exact congrArg Prod.fst h
  rw [Finset.sum_image hinj]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  have hf2 : f.coeff (Finsupp.single i 2) = 0 := coeff_sq_vanishes hf i
  have hg2 : g.coeff (Finsupp.single i 2) = 0 := coeff_sq_vanishes hg i
  simp [hf2, hg2, Finsupp.single_zero]

private lemma mul_coeff_cross {n : ℕ} {f g : MvPolynomial (Fin n) K}
    (hf : f.totalDegree ≤ 1) (hg : g.totalDegree ≤ 1) {i j : Fin n} (hij : i ≠ j) :
    (f * g).coeff (Finsupp.single i 1 + Finsupp.single j 1) =
      f.coeff (Finsupp.single i 1) * g.coeff (Finsupp.single j 1) +
        f.coeff (Finsupp.single j 1) * g.coeff (Finsupp.single i 1) := by
  classical
  rw [coeff_mul]
  let s : Finset ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) :=
    {(Finsupp.single i 1, Finsupp.single j 1), (Finsupp.single j 1, Finsupp.single i 1)}
  have hsub : s ⊆ HasAntidiagonal.antidiagonal (Finsupp.single i 1 + Finsupp.single j 1) := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [HasAntidiagonal.mem_antidiagonal]
    rcases hx with rfl | rfl
    · rfl
    · simp [add_comm]
  rw [← Finset.sum_subset hsub]
  · have hdis : (Finsupp.single i 1, Finsupp.single j 1) ≠
        (Finsupp.single j 1, Finsupp.single i 1) := by
      intro h
      exact hij (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) (congrArg Prod.fst h))
    rw [Finset.sum_insert (by simpa [s] using hdis), Finset.sum_singleton]
  · intro x hx hxout
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : 1 < x.1.sum (fun _ e => e)
    · have hz : f.coeff x.1 = 0 := coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hf h1)
      simp [hz]
    · by_cases h2 : 1 < x.2.sum (fun _ e => e)
      · have hz : g.coeff x.2 = 0 := coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hg h2)
        simp [hz]
      · have hu : x.1.sum (fun _ e => e) ≤ 1 := by omega
        have hv : x.2.sum (fun _ e => e) ≤ 1 := by omega
        rcases exponentSum_le_one_shape hu with hu0 | ⟨a, ha⟩
        · have hx2 : x.2 = Finsupp.single i 1 + Finsupp.single j 1 := by
            rw [← hx, hu0, zero_add]
          rw [hx2, sum_cross i j] at hv
          omega
        · rcases exponentSum_le_one_shape hv with hv0 | ⟨b, hb⟩
          · have hx1 : x.1 = Finsupp.single i 1 + Finsupp.single j 1 := by
              rw [← hx, hv0, add_zero]
            rw [hx1, sum_cross i j] at hu
            omega
          · have hpair : Finsupp.single a 1 + Finsupp.single b 1 =
                Finsupp.single i 1 + Finsupp.single j 1 := by rw [← ha, ← hb, hx]
            have hab : a ≠ b := by
              intro hab
              subst hab
              by_cases hai : a = i
              · have hi := DFunLike.congr_fun hpair i
                rw [hai, ← Finsupp.single_add, Finsupp.single_eq_same, Finsupp.add_apply,
                  Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at hi
                exact absurd hi (by decide : (2 : ℕ) ≠ 1)
              · have hi := DFunLike.congr_fun hpair i
                rw [← Finsupp.single_add, Finsupp.single_eq_of_ne (Ne.symm hai), Finsupp.add_apply,
                  Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at hi
                exact absurd hi (by decide : (0 : ℕ) ≠ 1)
            have ha_mem : a = i ∨ a = j := by
              have := DFunLike.congr_fun hpair a
              simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne hab] at this
              by_cases hai : a = i
              · exact Or.inl hai
              · by_cases haj : a = j
                · exact Or.inr haj
                · simp [Finsupp.single_eq_of_ne hai, Finsupp.single_eq_of_ne haj] at this
            have hb_mem : b = i ∨ b = j := by
              have := DFunLike.congr_fun hpair b
              simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne hab.symm] at this
              by_cases hbi : b = i
              · exact Or.inl hbi
              · by_cases hbj : b = j
                · exact Or.inr hbj
                · simp [Finsupp.single_eq_of_ne hbi, Finsupp.single_eq_of_ne hbj] at this
            have hxmem : x ∈ s := by
              simp only [s, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, ha, hb]
              rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
              · exact absurd rfl hab
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact absurd rfl hab
            exact absurd hxmem hxout

private lemma quad_totalDegree (b : Fin 10 → K) (hb : ∀ j : Fin 10, b j ≠ 0) :
    (quad b).totalDegree = 2 := by
  apply le_antisymm
  · unfold quad
    refine le_trans (totalDegree_add _ _) ?_
    refine max_le ?_ ?_
    · refine le_trans (totalDegree_finsetSum _ _) ?_
      refine Finset.sup_le ?_
      intro i _
      refine le_trans (totalDegree_mul _ _) ?_
      simp [totalDegree_C, totalDegree_X_pow]
    · simp [totalDegree_C]
  · have hmem : Finsupp.single (0 : Fin 9) 2 ∈ (quad b).support := by
      rw [mem_support_iff, coeff_quad_sq]
      exact hb (Fin.castSucc 0)
    have hle := le_totalDegree hmem
    simp [Finsupp.sum_single_index] at hle
    exact hle

private lemma not_deg_one_factors (b : Fin 10 → K) (hb : ∀ j : Fin 10, b j ≠ 0)
    {f g : MvPolynomial (Fin 9) K} (hf : f.totalDegree ≤ 1) (hg : g.totalDegree ≤ 1)
    (hfg : f * g = quad b) : False := by
  let α : Fin 9 → K := fun i => f.coeff (Finsupp.single i 1)
  let β : Fin 9 → K := fun i => g.coeff (Finsupp.single i 1)
  have hsq : ∀ i, α i * β i = b (Fin.castSucc i) := by
    intro i
    have h := congrArg (fun p => p.coeff (Finsupp.single i 2)) hfg
    simpa [mul_coeff_sq hf hg, α, β, coeff_quad_sq] using h
  have hcross : ∀ i j, i ≠ j → α i * β j + α j * β i = 0 := by
    intro i j hij
    have h := congrArg (fun p => p.coeff (Finsupp.single i 1 + Finsupp.single j 1)) hfg
    simpa [mul_coeff_cross hf hg hij, α, β, coeff_quad_cross b hij] using h
  have hα : ∀ i, α i ≠ 0 := by
    intro i h
    have := hsq i
    rw [h, zero_mul] at this
    exact hb (Fin.castSucc i) this.symm
  have hβ : ∀ i, β i ≠ 0 := by
    intro i h
    have := hsq i
    rw [h, mul_zero] at this
    exact hb (Fin.castSucc i) this.symm
  let lam : Fin 9 → K := fun i => β i * (α i)⁻¹
  have hlam : ∀ i, β i = lam i * α i := by
    intro i
    simp [lam, mul_assoc, inv_mul_cancel₀ (hα i)]
  have hsum0 : ∀ i j, i ≠ j → lam i + lam j = 0 := by
    intro i j hij
    have h := hcross i j hij
    have h' : α i * α j * (lam i + lam j) = 0 := by
      calc
        α i * α j * (lam i + lam j) = α i * (lam j * α j) + α j * (lam i * α i) := by ring
        _ = α i * β j + α j * β i := by rw [← hlam j, ← hlam i]
        _ = 0 := h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (hα i) (hα j))
  have h01 := hsum0 0 1 (by decide)
  have h02 := hsum0 0 2 (by decide)
  have h12 := hsum0 1 2 (by decide)
  have h1 : lam 1 = -lam 0 := eq_neg_of_add_eq_zero_right h01
  have h2 : lam 2 = -lam 0 := eq_neg_of_add_eq_zero_right h02
  have hneg : -lam 0 + -lam 0 = 0 := by simpa [h1, h2] using h12
  have hzero : (2 : K) * lam 0 = 0 := by
    have hr : -lam 0 + -lam 0 = -((2 : K) * lam 0) := by ring
    rw [hr] at hneg
    exact neg_eq_zero.mp hneg
  have hlam0 : lam 0 ≠ 0 := by
    intro h
    exact hβ 0 (by simp [hlam 0, h])
  exact hlam0 ((mul_eq_zero.mp hzero).resolve_left (NeZero.ne (2 : K)))

lemma quad_irreducible (b : Fin 10 → K) (hb : ∀ j : Fin 10, b j ≠ 0) : Irreducible (quad b) := by
  refine ⟨?_, ?_⟩
  · intro hunit
    have hdeg : (quad b).totalDegree = 0 := (isUnit_iff_totalDegree_of_isReduced.mp hunit).2
    rw [quad_totalDegree b hb] at hdeg
    omega
  · intro f g hfg
    have hf0 : f ≠ 0 := by
      intro hf
      have h0 : (quad b).coeff (Finsupp.single (0 : Fin 9) 2) = 0 := by
        rw [hfg, hf, zero_mul]
        simp
      rw [coeff_quad_sq] at h0
      exact hb _ h0
    have hg0 : g ≠ 0 := by
      intro hg
      have h0 : (quad b).coeff (Finsupp.single (0 : Fin 9) 2) = 0 := by
        rw [hfg, hg, mul_zero]
        simp
      rw [coeff_quad_sq] at h0
      exact hb _ h0
    have hdeg : f.totalDegree + g.totalDegree = 2 := by
      have hmul : (f * g).totalDegree = f.totalDegree + g.totalDegree :=
        totalDegree_mul_of_isDomain hf0 hg0
      rw [← hmul, ← hfg, quad_totalDegree b hb]
    by_cases hfdeg : f.totalDegree = 0
    · left
      rw [totalDegree_eq_zero_iff_eq_C] at hfdeg
      rw [hfdeg]
      refine IsUnit.map C ?_
      refine isUnit_iff_ne_zero.mpr ?_
      intro h0
      apply hf0
      rw [hfdeg, h0]
      simp
    · by_cases hgdeg : g.totalDegree = 0
      · right
        rw [totalDegree_eq_zero_iff_eq_C] at hgdeg
        rw [hgdeg]
        refine IsUnit.map C ?_
        refine isUnit_iff_ne_zero.mpr ?_
        intro h0
        apply hg0
        rw [hgdeg, h0]
        simp
      · have hf1 : f.totalDegree ≤ 1 := by omega
        have hg1 : g.totalDegree ≤ 1 := by omega
        exact False.elim (not_deg_one_factors b hb hf1 hg1 hfg.symm)

lemma quadricFractionField (K : Type) [Field K] [NeZero (2 : K)] [Countable K]
    (b : Fin 10 → K) (hb : ∀ j : Fin 10, b j ≠ 0) :
    (Ideal.span {quad b}).IsPrime ∧
      Countable (FractionRing (MvPolynomial (Fin 9) K ⧸ Ideal.span {quad b})) ∧
      ∃ y : Fin 10 → FractionRing (MvPolynomial (Fin 9) K ⧸ Ideal.span {quad b}),
        y ≠ 0 ∧ ∑ j : Fin 10, algebraMap K _ (b j) * y j ^ 2 = 0 := by
  let p := quad b
  let A := MvPolynomial (Fin 9) K ⧸ Ideal.span {p}
  let Kψ := FractionRing A
  have hprime : Prime p := (UniqueFactorizationMonoid.irreducible_iff_prime).mp (quad_irreducible b hb)
  haveI : (Ideal.span {p}).IsPrime := Ideal.isPrime_span_singleton_of_prime hprime
  have hcard : Cardinal.mk (MvPolynomial (Fin 9) K) ≤ Cardinal.aleph0 := by
    refine MvPolynomial.cardinalMk_le_max.trans ?_
    simp [Cardinal.mk_le_aleph0]
  haveI : Countable (MvPolynomial (Fin 9) K) := Cardinal.mk_le_aleph0_iff.mp hcard
  haveI : Countable A := (Ideal.Quotient.mk_surjective (I := Ideal.span {p})).countable
  haveI : Countable Kψ :=
    (IsLocalization.mk'_surjective (nonZeroDivisors A) (S := Kψ)).countable
  let mk := Ideal.Quotient.mk (Ideal.span {p})
  let ι : A →+* Kψ := algebraMap A Kψ
  let y : Fin 10 → Kψ := Fin.snoc (fun i => ι (mk (X i))) 1
  refine ⟨inferInstance, inferInstance, y, ?_, ?_⟩
  · intro hy
    have h1 : y (Fin.last 9) = 0 := congrFun hy (Fin.last 9)
    simp only [y, Fin.snoc_last] at h1
    exact one_ne_zero h1
  · rw [Fin.sum_univ_castSucc]
    simp only [y, Fin.snoc_castSucc, Fin.snoc_last, one_pow, mul_one]
    have hcoord : ∀ c : K, algebraMap K Kψ c = ι (mk (C c)) := by
      intro c
      rw [IsScalarTower.algebraMap_apply K A Kψ]
      have hcomp := Ideal.Quotient.mk_comp_algebraMap (R₁ := K)
        (A := MvPolynomial (Fin 9) K) (I := Ideal.span {p})
      have happ := congrFun (congrArg DFunLike.coe hcomp) c
      rw [RingHom.comp_apply, MvPolynomial.algebraMap_eq] at happ
      rw [happ.symm]
    have hterm : ∀ i : Fin 9,
        algebraMap K Kψ (b (Fin.castSucc i)) * (ι (mk (X i))) ^ 2 =
          ι (mk (C (b (Fin.castSucc i)) * X i ^ 2)) := by
      intro i
      rw [hcoord, ← map_pow ι, ← map_mul ι, ← map_pow mk, ← map_mul mk]
    have hsum : ∑ i : Fin 9, algebraMap K Kψ (b (Fin.castSucc i)) * (ι (mk (X i))) ^ 2 =
        ∑ i : Fin 9, ι (mk (C (b (Fin.castSucc i)) * X i ^ 2)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact hterm i
    rw [hsum, ← map_sum ι]
    have hlast : algebraMap K Kψ (b (Fin.last 9)) = ι (mk (C (b (Fin.last 9)))) := hcoord _
    rw [hlast, ← map_add ι, ← map_sum mk, ← map_add mk]
    have hmk : mk p = 0 := by simp [mk, Ideal.Quotient.mk_singleton_self]
    have hp : (∑ i : Fin 9, C (b (Fin.castSucc i)) * X i ^ 2) + C (b (Fin.last 9)) = p := by
      simp [p, quad]
    rw [hp, hmk, map_zero]


def H1 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] [Countable K] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ j : Fin 10, b j ≠ 0) →
      let Kψ := FractionRing (MvPolynomial (Fin 9) K ⧸ Ideal.span {quad b})
      ∀ p q : Kψ, p ≠ 0 → q ≠ 0 →
        IsEmpty (CliffordAlgebra.even
          (QuadraticMap.weightedSumSquares Kψ (fun i => algebraMap K Kψ (a i))) ≃ₐ[Kψ]
          Matrix (Fin 8) (Fin 8) (QuaternionAlgebra Kψ p 0 q))

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] [Countable K] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ j : Fin 10, b j ≠ 0) →
      let Kψ := FractionRing (MvPolynomial (Fin 9) K ⧸ Ideal.span {quad b})
      (∀ x : Fin 9 → Kψ, (∑ i : Fin 9, algebraMap K Kψ (a i) * x i ^ 2) = 0 → x = 0) ∧
        (∀ (c : Kψ), c ≠ 0 → ∀ (u : Fin 4 → Kψ), (∀ j : Fin 4, u j ≠ 0) →
          ∀ (T : (Fin 9 → Kψ) →ₗ[Kψ] ((Fin 4 → Bool) → Kψ)),
            ¬ ∀ x : Fin 9 → Kψ,
              (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
                c * ∑ i : Fin 9, algebraMap K Kψ (a i) * x i ^ 2)

theorem main : H1 → H2 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1.H2 := by
  intro hCliff hKeep
  intro K _ _ _ a ha haniso hpf hcliff b hb
  rcases quadricFractionField K b hb with ⟨hprime, hcount, y, hy0, hy⟩
  haveI : (Ideal.span {quad b}).IsPrime := hprime
  let Kψ := FractionRing (MvPolynomial (Fin 9) K ⧸ Ideal.span {quad b})
  let f : K →+* Kψ := algebraMap K Kψ
  refine ⟨Kψ, inferInstance, hcount, f, ⟨y, hy0, ?_⟩, ?_, ?_, ?_⟩
  · simpa [f] using hy
  · exact (hKeep K a ha haniso hpf hcliff b hb).1
  · exact (hKeep K a ha haniso hpf hcliff b hb).2
  · exact hCliff K a ha haniso hpf hcliff b hb


end

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R4
