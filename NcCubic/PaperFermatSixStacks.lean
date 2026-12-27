/- A-v66, the fourfold calculation after the three-part counting
theorem. Compare actual components on the schemes and fppf stacks. -/
module
public import NcCubic.PaperFermatSix
public import NcCubic.PaperFermatStack
public import NcCubic.PaperFixedImages
public import NcCubic.PaperRelativeCount

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Six
open AlgebraicGeometry Symmetry ProjectiveAut StackQuotient
attribute [local instance] Suitable.pointTopology
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}}
  (H : Suitable C (presentation (equation 6) (Nat.succ_pos 5)))

theorem same_image (Z W : Component) :
    H.atlas '' Z.val = H.atlas '' W.val ↔ kind Z = kind W := by
  let e := componentEquiv (by decide : 5 ≤ 6)
  obtain ⟨ρ,rfl⟩ := e.surjective Z
  obtain ⟨τ,rfl⟩ := e.surjective W
  rw [stack_image_iff (equation 6) H,
    show kind (e ρ) = sizes ρ from congrArg sizes (e.symm_apply_apply ρ),
    show kind (e τ) = sizes τ from congrArg sizes (e.symm_apply_apply τ)]
  refine (orbit_iff (by decide : 5 ≤ 6) ρ τ).trans ?_
  exact ⟨fun h => congrArg (fun p : Shapes 6 => p.val.parts) h,
    fun h => Subtype.ext (Nat.Partition.ext h)⟩

theorem fixed_quotient_counts :
    Nat.card (irreducibleComponents H.points) = 2 ∧
    Nat.card (irreducibleComponents ↥(Symmetry.nonzero (N := 6) (by decide)
      (H.atlas : PrimeSpectrum (Fixed 6) → H.points))) = 2 := by
  obtain ⟨_,_,_,_,_,hq⟩ := fermatStack 4 (by decide)
  obtain ⟨_,_,_,_,_,hc,_,hp⟩ := hq C H
  exact ⟨hc.trans shapes_count, hp.trans (hc.trans shapes_count)⟩

open RelativePGL
variable (s : Supports C (Nat.succ_pos 5))

theorem relative_counts :
    Nat.card (irreducibleComponents s.pair.points) = 2 ∧
    Nat.card (irreducibleComponents s.punctured) = 2 :=
  s.cardinalities (by decide)

theorem relative_dimensions :
    topologicalKrullDim (s.stackComponents (by decide) ⟨0,by decide⟩).val = 30 ∧
    topologicalKrullDim (s.stackStratum ⟨0,by decide⟩) = 30 ∧
    topologicalKrullDim (s.stackComponents (by decide) ⟨1,by decide⟩).val = 4 ∧
    topologicalKrullDim (s.stackStratum ⟨1,by decide⟩) = 4 := by
  obtain ⟨_,hc,_,_⟩ := (relativeCount 4 (by decide)).2 C s
  obtain ⟨e,he⟩ := hc
  let i : Relative.Index 6 := ⟨0,by decide⟩
  let j : Relative.Index 6 := ⟨1,by decide⟩
  obtain ⟨_,_,_,_,_,_,_,_,d,hd,h'd,h⟩ := he i
  obtain ⟨_,_,_,_,_,_,_,_,b,hb,h'b,g⟩ := he j
  have h₁ : d = 30 := Int.ofNat_inj.mp (h.trans (by decide))
  have h₂ : b = 4 := Int.ofNat_inj.mp (g.trans (by decide))
  subst d b
  exact ⟨hd,h'd,hb,h'b⟩

end NcCubic.Paper.Fermat.Six
