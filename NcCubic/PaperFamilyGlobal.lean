/- Global standard charts of the twisted exterior cube and its Jacobi
zero scheme. The comparison is over the coefficient space. -/
module
public import NcCubic.PaperFamilyProjection
public import NcCubic.PaperFamilyImmersion

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Incidence
open MvPolynomial JacobiEquations AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

variable {N : ℕ} (J : Ideal (MatrixRing N)) (d : Coeff N)

def trivialization {D : Type} [CommRing D] (e : ChartTarget J d ≃+* D) :
    (project J ⁻¹ᵁ coeffOpen d).toScheme ≅ Spec (CommRingCat.of D) :=
  chartIso J d ≪≫ Scheme.Spec.mapIso e.symm.toCommRingCatIso.op

theorem trivialization_project {D : Type} [CommRing D] (e : ChartTarget J d ≃+* D)
    (g : BaseRing d →+* D) (h : ∀ p, e (localMap J d p) = g p) :
    (project J ∣_ coeffOpen d) ≫ (coeffIso d).hom =
      (trivialization J d e).hom ≫ Spec.map (CommRingCat.ofHom g) := by
  rw [project_restrict,trivialization,Iso.trans_hom,Category.assoc,Category.assoc,
    Iso.inv_hom_id,Category.comp_id,Category.assoc]
  have he : localMap J d = e.symm.toRingHom.comp g := RingHom.ext fun p =>
    e.eq_symm_apply.mpr (h p)
  rw [he,CommRingCat.ofHom_comp,Spec.map_comp]
  rfl

def totalEquiv : ChartTarget ⊥ d ≃+* LocalRing d :=
  (Ideal.quotEquivOfEq Ideal.map_bot).trans (RingEquiv.quotientBot _)

def poissonEquiv : ChartTarget (jacobiIdeal N) d ≃+* ChartAlgebra (chartForm d) :=
  Ideal.quotEquivOfEq (matrixEval_ideal d)

abbrev totalIso := trivialization ⊥ d (totalEquiv d)
abbrev poissonIso := trivialization (jacobiIdeal N) d (poissonEquiv d)

theorem total_project :
    (project ⊥ ∣_ coeffOpen d) ≫ (coeffIso d).hom =
      (totalIso d).hom ≫ bundleProjection N (BaseRing d) := by
  apply trivialization_project
  intro p
  rw [totalEquiv,localMap,RingHom.comp_apply,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk]
  rfl

theorem poisson_project :
    (project (jacobiIdeal N) ∣_ coeffOpen d) ≫ (coeffIso d).hom =
      (poissonIso d).hom ≫ projection (chartForm d) := by
  apply trivialization_project
  intro p
  rw [poissonEquiv,localMap,RingHom.comp_apply,Ideal.quotEquivOfEq_mk]
  rfl

/-- The actual total space over smooth cubics. -/
abbrev TotalSpace (N : ℕ) : Scheme :=
  (project (N := N) ⊥ ⁻¹ᵁ smoothProjective N).toScheme

/-- The actual relative Poisson scheme, with the zero section included. -/
abbrev PoissonSpace (N : ℕ) : Scheme :=
  (project (jacobiIdeal N) ⁻¹ᵁ smoothProjective N).toScheme

def totalProjection (N : ℕ) : TotalSpace N ⟶ SmoothCubics N := smoothProjection ⊥
def poissonProjection (N : ℕ) : PoissonSpace N ⟶ SmoothCubics N := smoothProjection (jacobiIdeal N)

theorem equal_opens :
    project J ⁻¹ᵁ smoothProjective N = includeSpace J ⁻¹ᵁ project ⊥ ⁻¹ᵁ smoothProjective N := by
  rw [← Scheme.Hom.comp_preimage,includeSpace_project]

def closedEmbedding (N : ℕ) : PoissonSpace N ⟶ TotalSpace N :=
  ((space (jacobiIdeal N)).isoOfEq (equal_opens (jacobiIdeal N))).hom ≫ includeSmooth (jacobiIdeal N)

instance closedEmbedding_closed (N : ℕ) : IsClosedImmersion (closedEmbedding N) := by
  unfold closedEmbedding
  infer_instance

theorem closedEmbedding_project (N : ℕ) :
    closedEmbedding N ≫ totalProjection N = poissonProjection N := by
  rw [← cancel_mono (smoothProjective N).ι]
  simp only [closedEmbedding,includeSmooth,totalProjection,poissonProjection,smoothProjection,
    Scheme.isoOfEq_hom,Category.assoc,morphismRestrict_ι,morphismRestrict_ι_assoc,
    Scheme.homOfLE_ι_assoc,includeSpace_project]

end NcCubic.Paper.Family.Incidence
