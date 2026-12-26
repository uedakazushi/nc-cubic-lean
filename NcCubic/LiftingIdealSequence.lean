/- The exact sequence of the ideal sheaf and a closed immersion. -/
module
public import NcCubic.LiftingAffine
public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules TopologicalSpace

variable {X : Scheme.{0}} {M N : X.Modules}

theorem affine_cover (U : X.Opens) :
    U ≤ ⨆ V : {V : X.affineOpens // V.1 ≤ U}, V.val.1 := by
  intro x hx
  obtain ⟨_,⟨W,hW,rfl⟩,hw,hle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  exact Opens.mem_iSup.mpr ⟨⟨⟨W,hW⟩,hle⟩,hw⟩

theorem epi_of_affine (f : M ⟶ N) (hs : ∀ V : X.affineOpens, Function.Surjective (f.app V.1)) :
    Epi f := by
  constructor
  intro T g h he
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  let F : TopCat.Sheaf Ab X := ⟨T.presheaf,T.isSheaf⟩
  apply F.eq_of_locally_eq' _ U (fun V => homOfLE V.2) (affine_cover U)
  intro V
  let i := homOfLE V.2
  change T.presheaf.map i.op (g.app U s) = T.presheaf.map i.op (h.app U s)
  rw [← Hom.app_presheaf_map,← Hom.app_presheaf_map]
  obtain ⟨t,ht⟩ := hs V.val (N.presheaf.map i.op s)
  rw [← ht]
  exact congrArg (fun a : M ⟶ T => a.app V.val.1 t) he

variable (I : X.IdealSheafData)
abbrev closedMap := unitToPushforwardUnit I.subschemeι

theorem closedMap_apply (U : X.Opens) (a : Γ(X,U)) :
    (closedMap I).app U a = I.subschemeι.app U a := rfl

theorem epi_closedMap : Epi (closedMap I) :=
  epi_of_affine _ (fun V => I.subschemeι_app_surjective V)

abbrev idealModule := kernel (closedMap I)
abbrev closedSeq : ShortComplex X.Modules :=
  ShortComplex.mk (kernel.ι (closedMap I)) (closedMap I) (kernel.condition _)

theorem closed_exact : (closedSeq I).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (closedMap I))
    (inferInstanceAs (Mono (kernel.ι (closedMap I)))) (epi_closedMap I)

end NcCubic.Paper.Lifting
