import Solution

open Filter MeasureTheory ProbabilityTheory GLNSpde.Draft
open scoped Topology

example (θ : ℝ) :
  ∃ finite : FiniteFamily WPlus,
    specifiesFiniteLaws (fun x => x.1) (fun x => glFiniteDrift θ x.1) (fun x => x.1) finite ∧
    (∃! X : PathFamily UpsilonPlus, isFellerDiffusion X ∧ glEnhancedPathLimit finite X) ∧
    ∀ X : PathFamily UpsilonPlus, isFellerDiffusion X → glEnhancedPathLimit finite X →
      (∀ v : UpsilonPlus, strictPositive v.1.1 →
        (∀ᵐ p ∂(X v : Measure (Path UpsilonPlus)), ∀ t, strictPositive (p t).1.1) ∧
        solvesSDE (X v) (fun u => u.1.1) (fun u => u.1.1) (glParticleDrift θ) ∧
        exponentialBrownianGibbs (X v)) ∧
      ∃ G : UpsilonPlus → PathLaw LPPlus, glEntirePathLimit finite X G ∧
        ∃ K : Time → Kernel LPPlus LPPlus, (∀ t, IsMarkovKernel (K t)) ∧
          (∀ v, isMarkovLaw K (G v) ∧ solvesSPDE Subtype.val (G v) (glDrift θ) 1) ∧
          (θ < 0 → ∃ μ : ProbabilityMeasure LPPlus, isConstantOneLaw μ ∧
            ∀ v, Tendsto (evaluationLaw (G v)) atTop (𝓝 μ)) :=
  GLNComparator.theorem14 θ

example (θ : ℝ) :
  ∃ finite : FiniteFamily WPlus,
    specifiesFiniteLaws (fun x => x.1) (fun x => glFiniteDrift θ x.1) (fun x => x.1) finite ∧
    finiteGLMatrixIdentification θ finite :=
  GLNComparator.matrixIdentification θ

example (ν : ℝ) :
  ∃ finite : FiniteFamily WPlus,
    specifiesFiniteLaws (fun x => x.1) (fun x => rvFiniteDrift ν x.1) (fun x => x.1) finite ∧
    finiteRiderValkoInterior finite ∧
    ∃ R : PathFamily LPPlus, entirePathLimit Subtype.val (fun x => x.1) finite R ∧
      ∃ K : Time → Kernel LPPlus LPPlus, (∀ t, IsMarkovKernel (K t)) ∧
        (∀ f, startsAt (R f) f ∧ isMarkovLaw K (R f) ∧ solvesSPDE Subtype.val (R f) (rvDrift ν) 1) ∧
        (-1 < ν → ∃ (m : ProbabilityMeasure UpsilonPlus) (μ : ProbabilityMeasure LPPlus),
          inverseBesselStateLaw (inverseBesselKernelPhysical ν) m ∧
          graphLaw (fun v f => ∀ z, f.1.1 z = positiveProduct v z) m μ ∧
          ∀ f, Tendsto (evaluationLaw (R f)) atTop (𝓝 μ)) :=
  GLNComparator.theorem16RiderValko ν

example (s : ℂ) :
  ∃ finite : FiniteFamily W,
    specifiesFiniteLaws (fun x => x.1) (fun x => hpFiniteDrift s x.1)
      (fun x => hpFiniteDiffusion x.1) finite ∧
    finiteCauchyInterior finite ∧
    ∃ H : PathFamily (LP (1 / 2)), entirePathLimit Subtype.val (fun x => x.1) finite H ∧
      ∃ K : Time → Kernel (LP (1 / 2)) (LP (1 / 2)),
        (∀ t, IsMarkovKernel (K t)) ∧
        (∀ f, startsAt (H f) f ∧ isMarkovLaw K (H f) ∧ solvesSPDE Subtype.val (H f) (hpDrift s) 2) ∧
        (s.im = 0 → -(1 / 2 : ℝ) < s.re →
          ∃ (m : ProbabilityMeasure Upsilon) (μ : ProbabilityMeasure (LP (1 / 2))),
            huaPickrellStateLaw (huaPickrellKernelFromOrbital s.re) m ∧
            graphLaw (fun v f => ∀ z, f.1.1 z = signedProduct (1 / 2) v z) m μ ∧
            ∀ f, Tendsto (evaluationLaw (H f)) atTop (𝓝 μ)) :=
  GLNComparator.theorem16Cauchy s

example (s : ℂ) :
  ∀ (finite : FiniteFamily W) (H : PathFamily (LP (1 / 2))),
    specifiesFiniteLaws (fun x => x.1) (fun x => hpFiniteDrift s x.1)
      (fun x => hpFiniteDiffusion x.1) finite →
    entirePathLimit Subtype.val (fun x => x.1) finite H →
    ∀ f, assumption17 (H f) →
      ∀ M, isSPDEMartingale Subtype.val (H f) (hpDrift s) 2 M →
        (∀ᵐ p ∂(H f : Measure (Path (LP (1 / 2)))), ∀ t,
          gammaHP (p t).1 = gammaHP (p 0).1 - (deriv (M p t).1 0).re +
            timeIntegral (fun r => 2 * (s.im - s.re * gammaHP (p r).1)) t) ∧
        ∃ ν : PathLaw (HpJointState (1 / 2)),
          graphLaw (fun p q => ∃ roots, obeysAssumption17 p roots ∧
            ∀ t, (q t).1 = p t ∧ ∀ i, (q t).2 i = (roots t i)⁻¹) (H f) ν ∧
          solvesSDE ν Prod.snd (fun v i => Real.sqrt 2 * v.2 i) (hpJointDrift s) :=
  GLNComparator.proposition18 s


#print axioms GLNComparator.theorem14
#print axioms GLNComparator.matrixIdentification
#print axioms GLNComparator.theorem16RiderValko
#print axioms GLNComparator.theorem16Cauchy
#print axioms GLNComparator.proposition18

#print axioms GLNSpde.theorem14_proved
#print axioms GLNSpde.theorem16_proved
#print axioms GLNSpde.proposition18_proved
