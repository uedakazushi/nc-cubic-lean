/- On every nilpotent neighbourhood of the closed fibre all the
denominators are units.  In particular every linear representative of a
reduction solves the cleared equations on the reduced chart rings. -/
module
public import NcCubic.PolarAffineRestrict

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open CommRingCat (ofHom)
open SchemeAut (over projection chartι chartι_projection onChart chartι_transport)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
open SchemeAut (transformed)

namespace Patches
variable [IsLocalRing A] {F G : Equation (n+1) A} {φ : over F ≅ over G} (T : Patches φ)
  (F' G' : Equation (n+1) B) (e : A →+* B)
  (hF : F'.form = map e F.form) (hG : G'.form = map e G.form)
  {t : ℕ} (he : IsLocalRing.maximalIdeal A ^ t ≤ RingHom.ker e)

include he in
theorem unit_base (i : Fin (n+1)) :
    IsUnit (onChart F F' e hF i (T.b i)) := by
  have hk : (IsLocalRing.maximalIdeal A ^ t).map ((F.chart i).comp C) ≤
      RingHom.ker (onChart F F' e hF i) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap,RingHom.mem_ker]
    change F'.chart i (map e (C a)) = 0
    rw [map_C,RingHom.mem_ker.mp (he ha),map_zero,map_zero]
  have hs := Ideal.pow_mem_pow (T.small i) t
  rw [← Ideal.map_pow] at hs
  have hx := RingHom.mem_ker.mp (hk hs)
  rw [map_pow,map_sub,map_one] at hx
  have hn : IsNilpotent (onChart F F' e hF i (T.b i) - 1) := ⟨t,hx⟩
  simpa only [sub_add_cancel] using hn.isUnit_add_one

include he in
theorem reduced_ratio (g : Change (n+1) B)
    (hg : Induces (change F G F' G' e hF hG φ) g)
    (i a : Fin (n+1)) :
    onChart F F' e hF i (T.w i a) * transformed F' g.1 i i =
      onChart F F' e hF i (T.b i) ^ T.r * transformed F' g.1 i a :=
  T.specialized_ratio F' G' e hF hG g hg i (T.unit_base F' e hF he i) a

end Patches
end NcCubic.Paper.Moving
