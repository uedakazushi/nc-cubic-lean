/- A derivation on the torus vanishes when it annihilates the coordinate
units: its dual-number lift agrees with the constant lift. -/
module
public import NcCubic.PaperToricData
public import NcCubic.PaperToricArc

@[expose] public noncomputable section
namespace NcCubic.Paper.Toric
open AlgebraicGeometry CategoryTheory Geometry VectorFields Infinitesimal
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {X : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)}
variable {R : Type} [CommRing R] [Algebra ℂ R]

def jet (d : Derivation ℂ R R) : R →ₐ[ℂ] DualNumber R where
  toFun a := pair a (d a)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [Derivation.leibniz,mul_comm]
  commutes' c := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']

namespace Data
variable (T : Data f n)

theorem coords_universal :
    letI : Algebra ℂ Γ(X,T.U.val) := (AffineSmoothness.coefficientMap f T.U.val).toAlgebra
    coordinates T.u (Point.universal f T.U) (Point.universal_in f T.U) = T.u := by
  let : Algebra ℂ Γ(X,T.U.val) := (AffineSmoothness.coefficientMap f T.U.val).toAlgebra
  funext i
  apply Units.ext
  exact Point.value_universal f T.U _

theorem hom_ext {e g : letI : Algebra ℂ Γ(X,T.U.val) :=
    (AffineSmoothness.coefficientMap f T.U.val).toAlgebra
    Γ(X,T.U.val) →ₐ[ℂ] R} (h : ∀ i, e (T.u i) = g (T.u i)) (a : Γ(X,T.U.val)) :
    e a = g a := by
  let : Algebra ℂ Γ(X,T.U.val) := (AffineSmoothness.coefficientMap f T.U.val).toAlgebra
  let p := Point.universal f T.U
  have hp := Point.universal_in f T.U
  have heq : p.map e = p.map g := by
    apply congrArg Subtype.val (show (⟨p.map e,hp.map e⟩ : {q : Point f R // q.In T.U.val}) =
      ⟨p.map g,hp.map g⟩ from ?_)
    apply (T.iso R).1
    refine (T.coordinates_map p hp e).trans (Eq.trans ?_ (T.coordinates_map p hp g).symm)
    rw [T.coords_universal]
    funext i
    apply Units.ext
    exact h i
  have eq := (p.value_map e T.U.val hp a).symm.trans
    ((Point.value_congr heq _ _ _ a).trans (p.value_map g T.U.val hp a))
  rw [Point.value_universal] at eq
  exact eq

theorem derivation_zero (d : Der f T.U.val) (h : ∀ i, d (T.u i) = 0)
    (a : Γ(X,T.U.val)) : d a = 0 := by
  let : Algebra ℂ Γ(X,T.U.val) := (AffineSmoothness.coefficientMap f T.U.val).toAlgebra
  have he (i : Fin n) : jet d (T.u i) = extend Γ(X,T.U.val) (T.u i) :=
    TrivSqZeroExt.ext rfl (h i)
  exact congrArg TrivSqZeroExt.snd (T.hom_ext (R := DualNumber Γ(X,T.U.val)) he a)

end Data
end NcCubic.Paper.Toric
