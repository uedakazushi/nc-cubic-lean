/- A local bivector in normalized coordinates. Its entries lift to
the cone with weight two. On intersections the lift changes by terms
containing the radial field. -/
module

public import NcCubic.PaperCIConormal

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction
open LowTwist LowTwist.Variety

variable {r n p : ℕ} {Z : Variety r n}

abbrev Entries (Z : Variety r n) := ∀ a : Idx r, Idx r → Idx r → Z.R a

def lift (f : Entries Z) (x : Z.Point) (a : Idx r) (ha : x.coord a ≠ 0)
    (j k : Idx r) : ℂ := x.coord a ^ 2 * cEv x a ha (f a j k)

structure Compatible (f : Entries Z) : Prop where
  skew : ∀ a j k, f a k j = -f a j k
  normalized : ∀ a j, f a j a = 0
  tangent : ∀ (x : Z.Point) (a : Idx r) (ha : x.coord a ≠ 0) i j,
    grad x i ⬝ᵥ lift f x a ha j = 0
  change : ∀ (x : Z.Point) (a b : Idx r) (ha : x.coord a ≠ 0) (hb : x.coord b ≠ 0),
    ∃ u w : Vec r, ∀ j k, lift f x a ha j k =
      lift f x b hb j k + x.coord j * u k + w j * x.coord k

namespace Compatible
variable {f : Entries Z} (hf : Compatible f)
include hf

theorem admissible (x : Z.Point) (a : Idx r) (ha : x.coord a ≠ 0) :
    Admissible (grad x).row x.coord (lift f x a ha) where
  independent := independent x
  radial := (tangency x _).mp (radial x)
  skew j k := by rw [lift,lift,hf.skew,map_neg,mul_neg]
  tangent := hf.tangent x a ha

theorem invariant (D : Orientation Z p) (W : Z.Index → Vec r) (v : Fin p → Vec r)
    (x : Z.Point) (a b : Idx r) (ha : x.coord a ≠ 0) (hb : x.coord b ≠ 0) :
    density D W v x.coord (lift f x a ha) =
      density D W v x.coord (lift f x b hb) := by
  obtain ⟨u,w,h⟩ := hf.change x a b ha hb
  rw [show lift f x a ha = _ from funext fun j => funext (h j)]
  exact density_radial _ _ _ _ _ _ _

theorem exists_form (D : Orientation Z p) (s : Z.Args p) :
    ∃ c : ℂ, ∀ (a : Idx r) (ha : s.x.coord a ≠ 0) W,
      density D W s.v s.x.coord (lift f s.x a ha) = (pairing (grad s.x).row W).det * c := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp s.x.ne
  obtain ⟨c,hc⟩ := exists_residue D _ s.v _ _ (hf.admissible s.x a ha)
    (fun i j => (tangency s.x _).mp (s.mem j) i)
  exact ⟨c,fun b hb W => (hf.invariant D W s.v s.x b a hb ha).trans (hc W)⟩

def form (D : Orientation Z p) : Z.Value p :=
  fun s => (hf.exists_form D s).choose

theorem form_spec (D : Orientation Z p) (s : Z.Args p)
    (a : Idx r) (ha : s.x.coord a ≠ 0) (W : Z.Index → Vec r) :
    density D W s.v s.x.coord (lift f s.x a ha) =
      (pairing (grad s.x).row W).det * hf.form D s :=
  (hf.exists_form D s).choose_spec a ha W

end Compatible
end NcCubic.Paper.Adjunction
