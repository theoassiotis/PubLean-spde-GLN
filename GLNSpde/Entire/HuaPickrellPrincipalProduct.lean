import GLNSpde.Entire.HuaPickrellISDEStaticLift

/-! Definition 1.5 of arXiv:2605.06429v1 in the equilibrium state coordinates.
The two genus-one exponential factors cancel the trace exponential at each
finite cutoff. The signed canonical homeomorphism gives locally uniform
convergence to the entire equilibrium from convergence of the cutoff states. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology BigOperators

namespace GLNSpde
open Draft

private def principalCutoffRadius (k : ℕ) : ℝ := (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2

private theorem principalCutoffRadius_pos (k : ℕ) : 0 < principalCutoffRadius k := by
  unfold principalCutoffRadius
  positivity

private theorem principalCutoffRadius_tendsto : Tendsto principalCutoffRadius atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h' : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using h
  have h₂ := h'.pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h₂
  unfold principalCutoffRadius
  simp_rw [Nat.cast_add, Nat.cast_one]
  exact h₂

private def truncateAboveCutoff (a : ℕ → ℝ) (k i : ℕ) : ℝ :=
  if principalCutoffRadius k < a i then a i else 0

private theorem truncateAboveCutoff_nonneg {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (k i : ℕ) :
    0 ≤ truncateAboveCutoff a k i := by
  unfold truncateAboveCutoff
  split_ifs <;> simp_all

private theorem truncateAboveCutoff_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (k i : ℕ) :
    truncateAboveCutoff a k i ≤ a i := by
  unfold truncateAboveCutoff
  split_ifs <;> simp_all

private theorem truncateAboveCutoff_antitone {a : ℕ → ℝ} (ha : orderedNonnegative a) (k : ℕ) :
    Antitone (truncateAboveCutoff a k) := by
  intro i j hij
  by_cases hj : principalCutoffRadius k < a j
  · simp only [truncateAboveCutoff, ite_eq_left hj, ite_eq_left (hj.trans_le (ha.1 hij))]
    exact ha.1 hij
  · rw [truncateAboveCutoff, ite_eq_right hj]
    exact truncateAboveCutoff_nonneg ha.2 k i

private theorem truncateAboveCutoff_tendsto {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ℕ) :
    Tendsto (fun k => truncateAboveCutoff a k i) atTop (𝓝 (a i)) := by
  apply tendsto_const_nhds.congr'
  by_cases hz : a i = 0
  · simp [truncateAboveCutoff, hz]
  · filter_upwards [principalCutoffRadius_tendsto.eventually (gt_mem_nhds ((ha i).lt_of_ne (Ne.symm hz)))]
      with k hk
    exact (ite_eq_left hk).symm

private theorem isFinite_principalCutoff {a : ℕ → ℝ} (ha : Summable (fun i => (a i)^2))
    (k : ℕ) : {i | principalCutoffRadius k < a i}.Finite := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((OV.tendsto_abs_of_summable_sq ha).eventually (gt_mem_nhds (principalCutoffRadius_pos k)))
  refine (Set.finite_lt_nat n).subset ?_
  intro i hi
  exact lt_of_not_ge fun hni => (not_lt_of_ge (hi.le.trans (le_abs_self (a i)))) (hn i hni)

private def principalCutoffIndices (a : ℕ → ℝ) (ha : Summable (fun i => (a i)^2)) (k : ℕ) : Finset ℕ :=
  (isFinite_principalCutoff ha k).toFinset

private def principalCutoffState (v : Upsilon) (k : ℕ) : Upsilon := by
  let a := truncateAboveCutoff v.val.1 k
  let b := truncateAboveCutoff v.val.2.1 k
  have ha := truncateAboveCutoff_nonneg v.property.1.2 k
  have hb := truncateAboveCutoff_nonneg v.property.2.1.2 k
  have hs (i : ℕ) : 0 ≤ a i ^ 2 + b i ^ 2 := by positivity
  have hle (i : ℕ) : a i ^ 2 + b i ^ 2 ≤ v.val.1 i ^ 2 + v.val.2.1 i ^ 2 :=
    add_le_add (pow_le_pow_left₀ (ha i) (truncateAboveCutoff_le v.property.1.2 k i) 2)
      (pow_le_pow_left₀ (hb i) (truncateAboveCutoff_le v.property.2.1.2 k i) 2)
  exact ⟨(a, b, principalCutoff v k, ∑' i, (a i ^ 2 + b i ^ 2)),
    ⟨truncateAboveCutoff_antitone v.property.1 k, ha⟩,
    ⟨truncateAboveCutoff_antitone v.property.2.1 k, hb⟩,
    Summable.of_nonneg_of_le hs hle v.property.2.2.1, le_rfl⟩

private theorem principalCutoffState_tendsto (v : Upsilon)
    (hδ : v.val.2.2.2 = sumSquares v.val)
    (hγ : Tendsto (principalCutoff v) atTop (𝓝 v.val.2.2.1)) :
    Tendsto (principalCutoffState v) atTop (𝓝 v) := by
  apply tendsto_subtype_rng.mpr
  apply Tendsto.prodMk_nhds
    (tendsto_pi_nhds.mpr (truncateAboveCutoff_tendsto v.property.1.2))
  apply Tendsto.prodMk_nhds
    (tendsto_pi_nhds.mpr (truncateAboveCutoff_tendsto v.property.2.1.2))
  apply Tendsto.prodMk_nhds hγ
  rw [hδ]
  apply tendsto_tsum_of_dominated_convergence v.property.2.2.1
  · intro i
    exact ((truncateAboveCutoff_tendsto v.property.1.2 i).pow 2).add
      ((truncateAboveCutoff_tendsto v.property.2.1.2 i).pow 2)
  · apply Eventually.of_forall
    intro k i
    rw [Real.norm_of_nonneg (by positivity)]
    exact add_le_add
      (pow_le_pow_left₀ (truncateAboveCutoff_nonneg v.property.1.2 k i)
        (truncateAboveCutoff_le v.property.1.2 k i) 2)
      (pow_le_pow_left₀ (truncateAboveCutoff_nonneg v.property.2.1.2 k i)
        (truncateAboveCutoff_le v.property.2.1.2 k i) 2)

private theorem principalCutoffIndices_mem {a : ℕ → ℝ} (ha : Summable (fun i => (a i)^2))
    (k i : ℕ) : i ∈ principalCutoffIndices a ha k ↔ principalCutoffRadius k < a i := by
  simp [principalCutoffIndices]

private theorem truncateAboveCutoff_eq_of_mem {a : ℕ → ℝ} (ha : Summable (fun i => (a i)^2))
    {k i : ℕ} (hi : i ∈ principalCutoffIndices a ha k) : truncateAboveCutoff a k i = a i :=
  ite_eq_left ((principalCutoffIndices_mem ha k i).mp hi)

private theorem truncateAboveCutoff_eq_zero_of_notMem {a : ℕ → ℝ} (ha : Summable (fun i => (a i)^2))
    {k i : ℕ} (hi : i ∉ principalCutoffIndices a ha k) : truncateAboveCutoff a k i = 0 :=
  ite_eq_right (fun h => hi ((principalCutoffIndices_mem ha k i).mpr h))

private theorem truncateAboveCutoff_summable {a : ℕ → ℝ} (ha : Summable (fun i => (a i)^2)) (k : ℕ) :
    Summable (truncateAboveCutoff a k) :=
  (hasSum_sum_of_ne_finset_zero (fun _ hi => truncateAboveCutoff_eq_zero_of_notMem ha hi)).summable

private theorem truncateAboveCutoff_tsum {a : ℕ → ℝ} (ha : Summable (fun i => (a i)^2)) (k : ℕ) :
    (∑' i, truncateAboveCutoff a k i) = ∑ i ∈ principalCutoffIndices a ha k, a i := by
  rw [tsum_eq_sum (fun i hi => truncateAboveCutoff_eq_zero_of_notMem ha hi)]
  apply Finset.sum_congr rfl
  exact fun i hi => truncateAboveCutoff_eq_of_mem ha hi

set_option maxHeartbeats 800000 in
private theorem principalCutoff_eq (v : Upsilon) (k : ℕ) :
    principalCutoff v k =
      (∑ i ∈ principalCutoffIndices v.val.1 (signedState_pos_sq_summable v) k, v.val.1 i) -
        (∑ i ∈ principalCutoffIndices v.val.2.1 (signedState_neg_sq_summable v) k, v.val.2.1 i) := by
  let p := truncateAboveCutoff v.val.1 k
  let m := truncateAboveCutoff v.val.2.1 k
  have hFun :
      (fun i : (ℕ ⊕ ℕ) => if principalCutoffRadius k < |signedParticle v i| then signedParticle v i else 0) =
        Sum.elim (fun i => -m i) p := by
    funext i
    cases i with
    | inl i =>
      change (if principalCutoffRadius k < |-v.val.2.1 i| then -v.val.2.1 i else 0) = -(m i)
      simp [m, truncateAboveCutoff, abs_of_nonneg (v.property.2.1.2 i), neg_ite]
    | inr i =>
      change (if principalCutoffRadius k < |v.val.1 i| then v.val.1 i else 0) = p i
      simp [p, truncateAboveCutoff, abs_of_nonneg (v.property.1.2 i)]
  have hm : Summable m := truncateAboveCutoff_summable (signedState_neg_sq_summable v) k
  have hp : Summable p := truncateAboveCutoff_summable (signedState_pos_sq_summable v) k
  calc
    _ = (∑' i, Sum.elim (fun j => -m j) p i) :=
      congrArg (fun g : ℕ ⊕ ℕ → ℝ => ∑' i, g i) hFun
    _ = (∑' i, -m i) + (∑' i, p i) := Summable.tsum_sum hm.neg hp
    _ = _ := by
      rw [tsum_neg, show (∑' i, m i) = _ from truncateAboveCutoff_tsum (signedState_neg_sq_summable v) k,
        show (∑' i, p i) = _ from truncateAboveCutoff_tsum (signedState_pos_sq_summable v) k]
      exact neg_add_eq_sub _ _

private theorem truncateAboveCutoff_tprod {a : ℕ → ℝ} (ha : Summable (fun i => (a i)^2))
    (k : ℕ) (s : ℝ) (z : ℂ) :
    (∏' i, canonicalFactor (s * truncateAboveCutoff a k i) z) =
      (∏ i ∈ principalCutoffIndices a ha k, (1 - z * (s * a i : ℝ))) *
        Complex.exp (z * (s * ∑ i ∈ principalCutoffIndices a ha k, a i : ℝ)) := by
  rw [tprod_eq_prod (fun i hi => by
    rw [truncateAboveCutoff_eq_zero_of_notMem ha hi]
    simp [canonicalFactor])]
  calc
    _ = ∏ i ∈ principalCutoffIndices a ha k, canonicalFactor (s * a i) z := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [truncateAboveCutoff_eq_of_mem ha hi]
    _ = _ := by
      simp only [canonicalFactor, Finset.prod_mul_distrib, ← Complex.exp_sum, Complex.ofReal_mul,
        Complex.ofReal_sum, Finset.mul_sum]

/-- The literal polynomial retaining each positive and negative rank strictly above the cutoff. -/
def huaPickrellPrincipalPolynomial (v : Upsilon) (k : ℕ) (z : ℂ) : ℂ :=
  (∏ i ∈ principalCutoffIndices v.val.1 (signedState_pos_sq_summable v) k, (1 - z * (v.val.1 i : ℂ))) *
    (∏ i ∈ principalCutoffIndices v.val.2.1 (signedState_neg_sq_summable v) k, (1 + z * (v.val.2.1 i : ℂ)))

private theorem huaPickrellPrincipalPolynomial_eq (v : Upsilon) (k : ℕ) (z : ℂ) :
    signedProduct (1 / 2) (principalCutoffState v k) z = huaPickrellPrincipalPolynomial v k z := by
  have hMass : (principalCutoffState v k).val.2.2.2 -
      sumSquares (principalCutoffState v k).val = 0 := sub_self _
  unfold signedProduct
  rw [hMass]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, sub_zero]
  change Complex.exp (-(principalCutoff v k : ℂ) * z) *
      (∏' i, canonicalFactor (truncateAboveCutoff v.val.1 k i) z) *
      (∏' i, canonicalFactor (-truncateAboveCutoff v.val.2.1 k i) z) = _
  rw [← show (∏' i, canonicalFactor (1 * truncateAboveCutoff v.val.1 k i) z) =
    (∏' i, canonicalFactor (truncateAboveCutoff v.val.1 k i) z) from by simp,
    ← show (∏' i, canonicalFactor (-1 * truncateAboveCutoff v.val.2.1 k i) z) =
      (∏' i, canonicalFactor (-truncateAboveCutoff v.val.2.1 k i) z) from by simp,
    truncateAboveCutoff_tprod (signedState_pos_sq_summable v),
    truncateAboveCutoff_tprod (signedState_neg_sq_summable v), principalCutoff_eq]
  simp only [one_mul, neg_one_mul, Complex.ofReal_sub, Complex.ofReal_neg, mul_neg,
    sub_neg_eq_add]
  let p := ∑ i ∈ principalCutoffIndices v.val.1 (signedState_pos_sq_summable v) k, v.val.1 i
  let m := ∑ i ∈ principalCutoffIndices v.val.2.1 (signedState_neg_sq_summable v) k, v.val.2.1 i
  let P := ∏ i ∈ principalCutoffIndices v.val.1 (signedState_pos_sq_summable v) k, (1 - z * (v.val.1 i : ℂ))
  let M := ∏ i ∈ principalCutoffIndices v.val.2.1 (signedState_neg_sq_summable v) k, (1 + z * (v.val.2.1 i : ℂ))
  change Complex.exp (-(↑p - ↑m) * z) * (P * Complex.exp (z * ↑p)) *
    (M * Complex.exp (-(z * ↑m))) = P * M
  calc
    _ = (P * M) * (Complex.exp (-(↑p - ↑m) * z) * Complex.exp (z * ↑p) * Complex.exp (-(z * ↑m))) := by
      ring
    _ = _ := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have h : -(↑p - ↑m) * z + z * (↑p : ℂ) + -(z * ↑m) = 0 := by ring
      rw [h, Complex.exp_zero, mul_one]

/-- The literal signed cutoff polynomials converge locally uniformly to the corrected canonical product. -/
theorem tendstoUniformlyOn_huaPickrellPrincipalPolynomial (v : Upsilon)
    (hδ : v.val.2.2.2 = sumSquares v.val)
    (hγ : Tendsto (principalCutoff v) atTop (𝓝 v.val.2.2.1)) :
    ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (huaPickrellPrincipalPolynomial v) (signedProduct (1 / 2) v) atTop K := by
  intro K hK
  have h := signedCanonicalHomeomorph.continuous.continuousAt.tendsto.comp
    (principalCutoffState_tendsto v hδ hγ)
  have hc := (continuous_subtype_val.comp continuous_subtype_val).continuousAt.tendsto.comp h
  have hu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hc) K hK
  have hLimit : ((signedCanonicalHomeomorph v).val.val : ℂ → ℂ) = signedProduct (1 / 2) v :=
    funext (signedCanonicalHomeomorph_apply v)
  change TendstoUniformlyOn
    (fun i z => (signedCanonicalHomeomorph (principalCutoffState v i)).val.val z)
    ((signedCanonicalHomeomorph v).val.val : ℂ → ℂ) atTop K at hu
  rw [hLimit] at hu
  simpa only [signedCanonicalHomeomorph_apply, huaPickrellPrincipalPolynomial_eq] using hu

/-- At the actual real-parameter equilibrium the cutoff limit identifies the entire pushforward. -/
theorem huaPickrellISDEEnhancedEquilibrium_principalProduct (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ∀ᵐ v ∂(huaPickrellISDEEnhancedEquilibrium s hs : Measure Upsilon),
      ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (huaPickrellPrincipalPolynomial v) (signedProduct (1 / 2) v) atTop K :=
  (huaPickrellISDEEnhancedEquilibrium_exact s hs).mono
    (fun v hv => tendstoUniformlyOn_huaPickrellPrincipalPolynomial v hv.1 hv.2)

private def signedIndices (v : Upsilon) (k : ℕ) : Finset (ℕ ⊕ ℕ) :=
  (principalCutoffIndices v.val.2.1 (signedState_neg_sq_summable v) k).disjSum
    (principalCutoffIndices v.val.1 (signedState_pos_sq_summable v) k)

private theorem signedIndices_mem (v : Upsilon) (k : ℕ) (i : ℕ ⊕ ℕ) :
    i ∈ signedIndices v k ↔ (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 < |signedParticle v i| := by
  cases i with
  | inl i =>
      rw [signedIndices, Finset.inl_mem_disjSum, principalCutoffIndices_mem]
      unfold principalCutoffRadius signedParticle
      rw [abs_neg, abs_of_nonneg (v.property.2.1.2 i)]
  | inr i =>
      rw [signedIndices, Finset.inr_mem_disjSum, principalCutoffIndices_mem]
      unfold principalCutoffRadius signedParticle
      rw [abs_of_nonneg (v.property.1.2 i)]

private theorem principalPolynomial_signedRanks (v : Upsilon) (k : ℕ) (z : ℂ) :
    (∏ i ∈ signedIndices v k, (1 - z * (signedParticle v i : ℂ))) =
      huaPickrellPrincipalPolynomial v k z := by
  rw [signedIndices, Finset.prod_disjSum, huaPickrellPrincipalPolynomial, mul_comm]
  simp [signedParticle]

/-- The finite set of point values strictly above the absolute cutoff. -/
def huaPickrellCutoffPoints (v : Upsilon) (k : ℕ) : Finset ℝ := by
  classical
  exact (signedIndices v k).image (signedParticle v)

theorem huaPickrellCutoffPoints_mem (v : Upsilon) (k : ℕ) (x : ℝ) :
    x ∈ huaPickrellCutoffPoints v k ↔
      x ∈ Set.range (signedParticle v) ∧ (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 < |x| := by
  classical
  simp only [huaPickrellCutoffPoints, Finset.mem_image, signedIndices_mem, Set.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, hi⟩
  · rintro ⟨⟨i, rfl⟩, hi⟩
    exact ⟨i, hi, rfl⟩

private theorem cutoffPointProduct_eq (v : Upsilon)
    (hS : ∀ i j, signedParticle v i ∈ {x : ℝ | x ≠ 0} →
      signedParticle v i = signedParticle v j → i = j) (k : ℕ) (z : ℂ) :
    (∏ x ∈ huaPickrellCutoffPoints v k, (1 - z * (x : ℂ))) =
      huaPickrellPrincipalPolynomial v k z := by
  classical
  rw [huaPickrellCutoffPoints, Finset.prod_image]
  · exact principalPolynomial_signedRanks v k z
  · intro i hi j _ hij
    exact hS i j (abs_pos.mp ((principalCutoffRadius_pos k).trans ((signedIndices_mem v k i).mp hi))) hij

/-- The product over the points of the actual simple configuration gives
the entire equilibrium on the same sample of the enhanced equilibrium. -/
theorem huaPickrellISDEEntireEquilibrium_cutoffProductGraph (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    graphLaw (fun v f => ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn
        (fun k z => ∏ x ∈ huaPickrellCutoffPoints v k, (1 - z * (x : ℂ)))
        f.val.val atTop K)
      (huaPickrellISDEEnhancedEquilibrium s hs) (huaPickrellISDEEntireEquilibrium s hs) := by
  obtain ⟨g, hg, hPoint, hMap⟩ := huaPickrellISDEEntireEquilibrium_graph s hs
  have hSimple := (huaPickrellISDEEnhancedEquilibrium_stateLaw s hs).1.1
  have hConv := huaPickrellISDEEnhancedEquilibrium_principalProduct s hs
  refine ⟨g, hg, ?_, hMap⟩
  filter_upwards [hPoint, hSimple, hConv] with v hPoint hSimple hConv K hK
  have hlim : ((g v).val.val : ℂ → ℂ) = signedProduct (1 / 2) v := funext hPoint
  rw [hlim]
  have hpol : (fun k z => ∏ x ∈ huaPickrellCutoffPoints v k, (1 - z * (x : ℂ))) =
      huaPickrellPrincipalPolynomial v :=
    funext (fun k => funext (cutoffPointProduct_eq v hSimple k))
  rw [hpol]
  exact hConv K hK

end GLNSpde
