import GLNSpde.Entire.RiderValkoISDEMarkov
import GLNSpde.Entire.HuaPickrellISDEEquilibrium

 


noncomputable section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology

namespace GLNSpde
open Draft

 
def riderValkoISDENativeHalfGramStateLaw (ν : ℝ) (hν : -1 < ν) :
    ProbabilityMeasure UpsilonPlus :=
  (ISDE.inverseLaguerreBoundaryHalfGramEquilibrium ν hν).map positiveISDEOmegaHomeomorph.symm

 


def RiderValkoISDEEquilibriumKernelBridge (ν : ℝ) (hν : -1 < ν)
    (KBes : ℝ → ℝ → ℝ) : Prop :=
  inverseBesselStateLaw KBes (riderValkoISDENativeHalfGramStateLaw ν hν)

/-- The entire law obtained from the actual physical half-Gram equilibrium. -/
def riderValkoISDEEntireEquilibrium (ν : ℝ) (hν : -1 < ν) : ProbabilityMeasure LPPlus :=
  (riderValkoISDENativeHalfGramStateLaw ν hν).map positiveCanonicalHomeomorph

theorem riderValkoISDEEntireEquilibrium_graph (ν : ℝ) (hν : -1 < ν) :
    graphLaw (fun v f => ∀ z, f.1.1 z = positiveProduct v z)
      (riderValkoISDENativeHalfGramStateLaw ν hν) (riderValkoISDEEntireEquilibrium ν hν) :=
  ⟨positiveCanonicalHomeomorph, positiveCanonicalHomeomorph.measurable,
    ae_of_all _ fun v z => positiveCanonicalHomeomorph_apply v z, rfl⟩

 

theorem tendsto_riderValkoISDEEntireEquilibrium (ν : ℝ) (hν : -1 < ν) (f : LPPlus) :
    Tendsto (evaluationLaw (riderValkoISDEEntireFamily ν f)) atTop
      (𝓝 (riderValkoISDEEntireEquilibrium ν hν)) := by
  let v := positiveCanonicalHomeomorph.symm f
  let x := positiveISDEOmega v
  let Q := riderValkoISDENativePathFamily ν
  have h := ISDE.tendsto_timeLaw_inverseLaguerreBoundaryPathLaw_halfGram ν
    (fun n => ISDE.Finite.finiteMatrixEigenvalueSemigroup_isGeneratorCore_symmetric ν (n+1))
    hν (diracProba x)
  change Tendsto (fun t => ISDE.timeLaw (ISDE.pathLaw Q (diracProba x)) t) atTop
    (𝓝 (ISDE.inverseLaguerreBoundaryHalfGramEquilibrium ν hν)) at h
  have hpoint : ISDE.pathLaw Q (diracProba x) = ISDE.pointLaw Q x := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.dirac_bind Q.kernel.measurable x
  rw [hpoint] at h
  have h' := (ProbabilityMeasure.continuous_map
    positiveISDEOmegaHomeomorph.symm.continuous).continuousAt.tendsto.comp h
  have h'' := (ProbabilityMeasure.continuous_map
    positiveCanonicalHomeomorph.continuous).continuousAt.tendsto.comp h'
  change Tendsto (fun t => ((ISDE.timeLaw (ISDE.pointLaw Q x) t).map
    positiveISDEOmegaHomeomorph.symm).map positiveCanonicalHomeomorph) atTop
      (𝓝 (riderValkoISDEEntireEquilibrium ν hν)) at h''
  apply h''.congr
  intro t
  change ((evaluationLaw (ISDE.pointLaw Q x) t).map positiveISDEOmegaHomeomorph.symm).map
    positiveCanonicalHomeomorph =
      evaluationLaw (positiveCanonicalPathLaw (riderValkoEnhancedPathLaw (ISDE.pointLaw Q x))) t
  rw [positiveCanonicalPathLaw, riderValkoEnhancedPathLaw]
  change _ = evaluationLaw (((ISDE.pointLaw Q x).map
    (fun p => (⟨positiveISDEOmegaHomeomorph.symm, positiveISDEOmegaHomeomorph.symm.continuous⟩ :
      C(ISDE.OmegaPlus, UpsilonPlus)).comp p)).map
    (fun p => (⟨positiveCanonicalHomeomorph, positiveCanonicalHomeomorph.continuous⟩ :
      C(UpsilonPlus, LPPlus)).comp p)) t
  rw [evaluationLaw_map_homeomorph, evaluationLaw_map_homeomorph]

end GLNSpde
