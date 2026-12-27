/- Tag 0CF1, applied with the property of being étale. The two
pullback squares for composition propagate the property from the
chosen neighbourhood of the section to the entire reach map. -/
module
public import NcCubic.StackQuotientSliceDiagram
public import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSource.LargestOpenSmoothSquare
public import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSourceTopologies.Etale
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Topologies.Fpqc.Coverings

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Slice
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {G : GroupoidScheme S}

theorem descent {X Y W L : Scheme.{0}} (f : X ⟶ Y) (g : W ⟶ Y) (hg : Smooth g)
    (v : L ⟶ X) (j : L ⟶ W) (e : v ≫ f = j ≫ g)
    (hv : Function.Surjective v) (hj : Etale j) (he : Etale (pullback.lift v j e)) :
    Etale f := by
  let : MorphismProperty.IsLocalAtTarget (@Etale : MorphismProperty Scheme.{0})
      (Scheme.precoverage @Smooth) :=
    .of_le Scheme.smoothPrecoverage_le_fpqcPrecoverage
  let : MorphismProperty.RespectsRight (@Etale : MorphismProperty Scheme.{0})
      (@IsOpenImmersion) := ⟨fun _ _ _ _ => by infer_instance⟩
  have hj' : (⊤ : L.Opens) ≤ largestOpen (@Etale) j :=
    (largestOpen_isGreatest_etale (@Etale) j).2
      (show Etale ((⊤ : L.Opens).ι ≫ j) by infer_instance)
  have ht : largestOpen (@Etale) f = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := hv x
    exact (mem_largestOpen_iff_of_smoothAt_etaleAt (@Etale) f j g v e y
      (InfinitesimalLifting.smoothAt_of_smooth g _)
      ((etale_iff_forall_etaleAt _).mp he y)).mpr (hj' trivial)
  have hx : Etale ((largestOpen (@Etale) f).ι ≫ f) :=
    (largestOpen_isGreatest_etale (@Etale) f).1
  rw [ht] at hx
  rw [← X.topIso.inv_hom_id_assoc f, Scheme.topIso_hom]
  infer_instance

theorem etale {Z D P : Over S} {ι : Z ⟶ G.objects} {a : D ⟶ G.arrows} {b : D ⟶ Z}
    (h : IsPullback a b G.source ι) (ht : Smooth G.target.left)
    (p : P ⟶ D) (hp : Etale p.left) (hf : Etale (p ≫ a ≫ G.target).left)
    (hs : Function.Surjective (p ≫ b).left) : Etale (a ≫ G.target).left := by
  obtain ⟨_,v,j,w,hv,hj,he⟩ := diagram h p hp hf hs
  exact descent _ _ ht _ _ w hv hj he

end NcCubic.Paper.StackQuotient.Slice
