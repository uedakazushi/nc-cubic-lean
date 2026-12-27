/- Every fppf covering sieve over the spectrum of an algebraically
closed field contains the identity. A nonempty member locally of
finite presentation has a closed point with trivial residue extension. -/
module
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.CoveringSieveDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeRealization

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {K : Type} [Field K] [IsAlgClosed K]

theorem splits {U : Scheme.{0}} (q : U ⟶ Spec (.of K))
    [LocallyOfFiniteType q] (u : U) : ∃ g, g ≫ q = 𝟙 _ := by
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints
    (Set.nonempty_of_mem (Set.mem_univ u)) isClosed_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint q x hx,pointOfClosedPoint_comp q x hx⟩

theorem split_site {V T : BigFppfOver C S hS} (q : V ⟶ T)
    (e : (BigFppfOver.toScheme C S hS).obj T ≅ Spec (.of K))
    (hq : LocallyOfFinitePresentation ((BigFppfOver.toScheme C S hS).map q))
    (u : (BigFppfOver.toScheme C S hS).obj V) : ∃ g, g ≫ q = 𝟙 _ := by
  let F := BigFppfOver.toScheme C S hS
  let A := Space.siteToOver C hS
  obtain ⟨s,hs⟩ := splits (F.map q ≫ e.hom) u
  have hv : s ≫ F.map q = e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc,e.inv_hom_id,hs]
  have hp : (e.hom ≫ s) ≫ (A.map q).left = 𝟙 _ := by
    rw [Category.assoc,show s ≫ (A.map q).left = e.inv from hv,e.hom_inv_id]
  let t : A.obj T ⟶ A.obj V := Over.homMk (e.hom ≫ s) (by
    rw [← Over.w (A.map q),← Category.assoc,hp]
    exact Category.id_comp _)
  obtain ⟨g,hg⟩ := A.map_surjective t
  exact ⟨g,A.map_injective (by rw [CategoryTheory.Functor.map_comp,hg,
    CategoryTheory.Functor.map_id]; exact Over.OverMorphism.ext hp)⟩

theorem mem_id {T : BigFppfOver C S hS}
    (e : (BigFppfOver.toScheme C S hS).obj T ≅ Spec (.of K)) {R : Sieve T}
    (hR : R ∈ BigFppfOver.topology C S hS T) : R (𝟙 T) := by
  obtain ⟨V,q,hq,_,hp,u,-⟩ := BigFppfOver.exists_mem_of_mem_topology C S hS hR
    (e.inv (IsLocalRing.closedPoint K))
  obtain ⟨g,hg⟩ := split_site q e hp u
  rw [← hg]
  exact R.downward_closed hq g

end NcCubic.Paper.RelativeFibre.Descent
