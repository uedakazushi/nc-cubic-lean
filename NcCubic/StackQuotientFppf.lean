/- Scheme openness can be checked on a covering sieve of the big
fppf site. This uses the actual images of all scheme points. -/
module
public import NcCubic.StackQuotientRealization
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Precoverage

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Tests
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
  {U : BigFppfOver B S hS}

attribute [local instance] Space.pointTopology

theorem open_of_cover {R : Sieve U} (hR : R ∈ BigFppfOver.topology B S hS U)
    (D : Set (Space.points B S hS (yoneda.obj U)))
    (hd : ∀ {V : BigFppfOver B S hS} (g : V ⟶ U), R.arrows g →
      IsOpen (Space.pointsMap B S hS _ (yoneda.map g) ⁻¹' D)) : IsOpen D := by
  obtain ⟨I,W,m,hg,hflat,hfp,hs⟩ := exists_family_of_mem_topology B S hS hR
  let V : I → BigFppfOver B S hS := fun i => Over.mk (m i ≫ U.hom)
  let g : ∀ i, V i ⟶ U := fun i => Over.homMk (m i)
  let f := fun i => Space.pointsMap B S hS _ (yoneda.map (g i))
  have ho : ∀ i, IsOpenMap (f i) := by
    intro i
    dsimp only [f]
    rw [Space.isOpenMap_pointsMap_yoneda_iff]
    have := hflat i
    have := hfp i
    exact (B.inclusion.map (m i)).isOpenMap
  have hall : ∀ x, ∃ i, x ∈ Set.range (f i) := by
    intro x
    obtain ⟨i,y,hy⟩ := hs (Space.pointsToScheme B S hS U x)
    obtain ⟨z,hz⟩ := Space.surjective_pointsToScheme B S hS (V i) y
    refine ⟨i,z,Space.injective_pointsToScheme B S hS U ?_⟩
    dsimp only [f]
    rw [Space.pointsToScheme_pointsMap_yoneda,hz]
    exact hy
  have e : D = ⋃ i, f i '' (f i ⁻¹' D) := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨i,z,rfl⟩ := hall x
      exact ⟨i,z,hx,rfl⟩
    · rintro ⟨i,z,hz,rfl⟩
      exact hz
  rw [e]
  exact isOpen_iUnion fun i => ho i _ (hd (g i) (hg i))

end NcCubic.Paper.StackQuotient.Tests
