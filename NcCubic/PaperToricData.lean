/- A torus action on a complex scheme, with equivariant identification
of an open affine subscheme with Gₘⁿ. The two functors of points are tested
on every affine complex scheme, including nonreduced test schemes. -/
module
public import NcCubic.PaperToricPoints
public import NcCubic.PaperToricLaurent

@[expose] public noncomputable section
namespace NcCubic.Paper.Toric
open AlgebraicGeometry CategoryTheory Geometry
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {X : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

def coordinates {U : X.Opens} (u : Tuple n Γ(X,U)) (p : Point f R) (h : p.In U) :
    Tuple n R := fun i => Units.map (p.value U h) (u i)

structure Action (f : X ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ) where
  act : ∀ {R : Type} [CommRing R] [Algebra ℂ R], Tuple n R → Point f R → Point f R
  one : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (p : Point f R), act 1 p = p
  mul : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (s t : Tuple n R) (p : Point f R),
    act s (act t p) = act (s*t) p
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (t : Tuple n R) (p : Point f R) (e : R →ₐ[ℂ] S),
      (act t p).map e = act (transport e t) (p.map e)

structure Data (f : X ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ) extends Action f n where
  U : X.affineOpens
  dense : Dense (U.val : Set X)
  u : Tuple n Γ(X,U.val)
  iso : ∀ (R : Type) [CommRing R] [Algebra ℂ R], Function.Bijective
    (fun p : {p : Point f R // p.In U.val} => coordinates u p.val p.property)
  stable : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (t : Tuple n R) (p : Point f R),
    p.In U.val → (act t p).In U.val
  equivariant : ∀ {R : Type} [CommRing R] [Algebra ℂ R]
    (t : Tuple n R) (p : Point f R) (h : p.In U.val),
      coordinates u (act t p) (stable t p h) = t * coordinates u p h

namespace Data
variable (T : Data f n)

theorem nonempty [Nonempty X] : Nonempty T.U.val := by
  obtain ⟨x,hx⟩ := T.dense.nonempty
  exact ⟨⟨x,hx⟩⟩

theorem coordinates_map (p : Point f R) (h : p.In T.U.val) (e : R →ₐ[ℂ] S) :
    coordinates T.u (p.map e) (h.map e) = transport e (coordinates T.u p h) := by
  ext i
  exact p.value_map e _ h (T.u i)

theorem equivariant_value (t : Tuple n R) (p : Point f R) (h : p.In T.U.val)
    (i : Fin n) : (T.act t p).value T.U.val (T.stable t p h) (T.u i) =
      (t i : R) * p.value T.U.val h (T.u i) :=
  congrArg (fun v : Tuple n R => (v i : R)) (T.equivariant t p h)

/-- Surjectivity is deduced from the torus identification on test algebras,
using the universal point of the actual affine open. -/
theorem laurent_surjects :
    ∃ e : Laurent n →+* Γ(X,T.U.val), Function.Surjective e := by
  let : Algebra ℂ Γ(X,T.U.val) := (AffineSmoothness.coefficientMap f T.U.val).toAlgebra
  let p := Point.universal f T.U
  have hp := Point.universal_in f T.U
  obtain ⟨e,he⟩ := realize (coordinates T.u p hp)
  obtain ⟨⟨q,hq⟩,hq'⟩ := (T.iso (Laurent n)).2 (universal n)
  have heq : q.map e = p := by
    apply congrArg Subtype.val (show (⟨q.map e,hq.map e⟩ : {z : Point f Γ(X,T.U.val) //
      z.In T.U.val}) = ⟨p,hp⟩ from ?_)
    apply (T.iso Γ(X,T.U.val)).1
    exact (T.coordinates_map q hq e).trans ((congrArg (transport e) hq').trans he)
  refine ⟨e.toRingHom,fun a => ⟨q.value T.U.val hq a,?_⟩⟩
  exact (q.value_map e _ hq a).symm.trans
    ((Point.value_congr heq _ _ hp a).trans (Point.value_universal f T.U a))

theorem dim_open : ringKrullDim Γ(X,T.U.val) ≤ n := by
  obtain ⟨e,h⟩ := T.laurent_surjects
  exact (ringKrullDim_le_of_surjective e h).trans (dimension_le n)

end Data
end NcCubic.Paper.Toric
