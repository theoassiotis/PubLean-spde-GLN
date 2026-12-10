import GLNSpde.Entire.GLPositiveTimeMass
import ISDE.Characteristic.ProjectedMassLaws

/-! The particle-law dependence on the initial enhancement in §1.1. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace GLNSpde
open Draft

/-- The positive-time particle paths recover the initial enhanced trace. -/
theorem glBoundaryProjectedLaw_ae_recoveredInitialTrace (θ : ℝ) (v : UpsilonPlus) :
    ∀ᵐ p ∂(ISDE.projectedLaw (positiveISDEPathLaw (glBoundaryPathFamily θ v))).toMeasure,
      ISDE.recoveredInitialTrace p = v.val.2 := by
  rw [ISDE.projectedLaw, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff ISDE.measurable_projectPath.aemeasurable
    (measurableSet_eq_fun ISDE.measurable_recoveredInitialTrace measurable_const)).mpr
  have hStart : ∀ᵐ p ∂(positiveISDEPathLaw (glBoundaryPathFamily θ v)).toMeasure,
      p 0 = positiveISDEOmega v := by
    rw [positiveISDEPathLaw, ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff positiveISDEPathHomeomorph.measurable.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mpr
    filter_upwards [(glBoundaryPathFamily_spec θ).1.1 v] with p hp
    rw [positiveISDEPathHomeomorph_apply, hp]
  filter_upwards [glBoundaryPathLaw_ae_exactMass_positive θ v, hStart] with p hp h0
  rw [ISDE.recoveredInitialTrace_projectPath p hp, h0, positiveISDEOmega_gamma]

/-- Distinct initial enhancements give different particle-path laws,
including when the initial particle ranks agree. -/
theorem glBoundaryProjectedLaw_ne_of_initialTrace_ne (θ : ℝ) {v w : UpsilonPlus}
    (h : v.val.2 ≠ w.val.2) :
    ISDE.projectedLaw (positiveISDEPathLaw (glBoundaryPathFamily θ v)) ≠
      ISDE.projectedLaw (positiveISDEPathLaw (glBoundaryPathFamily θ w)) := by
  intro he
  have hv := glBoundaryProjectedLaw_ae_recoveredInitialTrace θ v
  have hw := glBoundaryProjectedLaw_ae_recoveredInitialTrace θ w
  rw [← he] at hw
  obtain ⟨p, hpv, hpw⟩ := (hv.and hw).exists
  exact h (hpv.symm.trans hpw)

/-- The sum of the particle coordinates is continuous including time zero
almost surely precisely when the initial trace has no excess. -/
theorem glBoundaryParticleSum_continuous_iff_initialExact (θ : ℝ) (v : UpsilonPlus) :
    (∀ᵐ p ∂(glBoundaryPathFamily θ v : Measure (Path UpsilonPlus)),
      Continuous (fun t : Time => ∑' i, (p t).val.1 i)) ↔
    (∑' i, v.val.1 i) = v.val.2 := by
  have hGood := ((glBoundaryPathFamily_spec θ).1.1 v).and
    (glBoundaryPathFamily_ae_sum_particles_eq_trace θ v)
  constructor
  · intro hc
    obtain ⟨p, ⟨h0, hMass⟩, hCont⟩ := (hGood.and hc).exists
    let t : ℕ → Time := fun n => 1 / ((n : Time) + 1)
    have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have htp (n : ℕ) : 0 < t n := by
      dsimp [t]
      positivity
    have hTrace : Continuous (fun s : Time => (p s).val.2) :=
      (continuous_snd.comp continuous_subtype_val).comp p.continuous
    have htMass := (hTrace.tendsto 0).comp ht
    have hEq := tendsto_nhds_unique ((hCont.tendsto 0).comp ht)
      (htMass.congr (fun n => (hMass (t n) (htp n)).symm))
    rwa [h0] at hEq
  · intro he
    filter_upwards [hGood] with p hp
    have hEq : (fun t : Time => ∑' i, (p t).val.1 i) = fun t => (p t).val.2 := by
      funext t
      rcases eq_zero_or_pos t with rfl | ht
      · simpa only [hp.1] using he
      · exact hp.2 t ht
    rw [hEq]
    exact (continuous_snd.comp continuous_subtype_val).comp p.continuous


end GLNSpde
