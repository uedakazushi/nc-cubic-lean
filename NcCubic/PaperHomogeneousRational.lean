/- For a parameter scheme of finite type, transitivity on complex points
alone gives a dominant affine orbit chart. The argument uses only closed
point separation, finite covers and the domain property. -/
module
public import NcCubic.PaperHomogeneousCharts
public import NcCubic.PaperHomogeneousDominance

@[expose] public noncomputable section
namespace NcCubic.Paper.Homogeneous.Family
open AlgebraicGeometry CategoryTheory Geometry TopologicalSpace
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)} {g : Y ⟶ Spec (CommRingCat.of ℂ)}
variable (F : Family g f) (x : Point f ℂ) (U : X.affineOpens)

def RationalTransitive : Prop :=
  ∀ p : Point f ℂ, ∃ t : Point g ℂ, F.orbit x t = p

def pull (W : {W : Y.affineOpens // F.Good x U.val W}) : Γ(X,U.val) →+* Γ(Y,W.val.val) :=
  letI : Algebra ℂ Γ(Y,W.val.val) := (AffineSmoothness.coefficientMap g W.val.val).toAlgebra
  (F.orbit x (Point.universal g W.val)).value U.val W.property

theorem pull_value (W : {W : Y.affineOpens // F.Good x U.val W})
    (t : Point g ℂ) (ht : t.In W.val.val) (hu : (F.orbit x t).In U.val) (a : Γ(X,U.val)) :
    t.value W.val.val ht (F.pull x U W a) = (F.orbit x t).value U.val hu a := by
  let : Algebra ℂ Γ(Y,W.val.val) := (AffineSmoothness.coefficientMap g W.val.val).toAlgebra
  let q := Point.universal g W.val
  let e := t.algValue W.val.val ht
  have he : (F.orbit x q).map e = F.orbit x t :=
    (F.orbit_map x q e).trans (congrArg (F.orbit x) (t.map_universal W.val ht))
  exact ((F.orbit x q).value_map e U.val W.property a).symm.trans
    (Point.value_congr he U.val _ hu a)

theorem detects [IsIntegral X] [LocallyOfFiniteType f] [Nonempty U.val]
    (ht : F.RationalTransitive x) {a : Γ(X,U.val)} (ha : a ≠ 0) :
    ∃ (t : Point g ℂ) (h : (F.orbit x t).In U.val), (F.orbit x t).value U.val h a ≠ 0 := by
  let : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  let : Algebra.FiniteType ℂ Γ(X,U.val) := Point.finiteType f U
  obtain ⟨e,he⟩ := separates ha
  obtain ⟨t,ht'⟩ := ht ((Point.universal f U).map e)
  rw [← Point.value_universal f U a,← Point.value_map] at he
  have hu : (F.orbit x t).In U.val := ht'.symm ▸ (Point.universal_in f U).map e
  exact ⟨t,hu,fun h => he ((Point.value_congr ht' U.val hu _ a).symm.trans h)⟩

theorem dominant_chart [IsIntegral X] [LocallyOfFiniteType f] [Nonempty U.val]
    [NoetherianSpace Y] (ht : F.RationalTransitive x) :
    ∃ W, Function.Injective (F.pull x U W) := by
  obtain ⟨s,hs⟩ := F.finite_charts x U.val
  have hd (a : Γ(X,U.val)) (ha : a ≠ 0) : ∃ i ∈ s, F.pull x U i a ≠ 0 := by
    obtain ⟨t,hu,he⟩ := F.detects x U ht ha
    obtain ⟨W,hW,hw⟩ := hs t hu
    refine ⟨W,hW,fun hz => he ?_⟩
    rw [← F.pull_value x U W t hw hu a,hz,map_zero]
  obtain ⟨W,-,hw⟩ := dominant s (fun W => Γ(Y,W.val.val)) (F.pull x U) hd
  exact ⟨W,hw⟩

end NcCubic.Paper.Homogeneous.Family
