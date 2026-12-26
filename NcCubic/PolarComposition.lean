/- Composition of two everywhere-defined homogeneous lifts of automorphisms.
The degrees multiply, even without any choice of a pullback isomorphism
for the hyperplane line bundle. -/
module
public import NcCubic.PolarBaseLocus
public import NcCubic.CubicDifferential

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open AlgebraicGeometry CategoryTheory MvPolynomial Family Geometry LinearAction
open CanonicalHypersurface (embedding)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

section
variable {N : ℕ}

def substitute (q p : Tuple N) : Tuple N := fun i => aeval p (q i)

theorem value_substitute (q p : Tuple N) (x : Vec N) :
    value (substitute q p) x = value q (value p x) := by
  have he : (eval x).comp (aeval p).toRingHom = eval (value p x) := by
    ext
    · simp
    · simp [value]
  funext i
  exact congrArg (fun u => u (q i)) he

theorem degree_substitute {p q : Tuple N} {d e : ℕ}
    (hp : ∀ i, (p i).IsHomogeneous d) (hq : ∀ i, (q i).IsHomogeneous e) (i : Fin N) :
    (substitute q p i).IsHomogeneous (d*e) := (hq i).aeval _ hp

theorem value_X (x : Vec N) : value X x = x := funext fun i => eval_X i

end

variable {n : ℕ} {F : Equation (n+1) ℂ} {φ ψ : Aut (over F)} {p q : Tuple (n+1)}

structure Lift (F : Equation (n+1) ℂ) (φ : Aut (over F)) (p : Tuple (n+1)) (d : ℕ) :
    Prop where
  homogeneous : ∀ i, (p i).IsHomogeneous d
  everywhere : Everywhere F p
  describes : Describes F φ p

variable {d e : ℕ}

theorem Lift.apply (hp : Lift F φ p d) (x : Vec (n+1)) (hx : x ≠ 0) (hf : eval x F.form = 0) :
    ∃ h : eval (value p x) F.form = 0, φ.asIso.hom.left (point F x hx hf) =
      point F (value p x) (hp.everywhere x hx hf) h := by
  have hE := hp.describes x hx hf (hp.everywhere x hx hf)
  have hz : eval (value p x) F.form = 0 := by
    rw [← mem_ambientPoint _ (hp.everywhere x hx hf) F.homogeneous,← hE]
    change Q F F.form ∈ (φ.asIso.hom.left (point F x hx hf)).asHomogeneousIdeal
    rw [cone_rel]
    exact (φ.asIso.hom.left (point F x hx hf)).asHomogeneousIdeal.toIdeal.zero_mem
  refine ⟨hz,(embedding F.form F.homogeneous).isClosedEmbedding.injective ?_⟩
  rw [embedding_point,hE]

theorem Lift.mul (hq : Lift F ψ q e) (hp : Lift F φ p d) :
    Lift F (ψ * φ) (substitute q p) (d*e) := by
  refine ⟨degree_substitute hp.homogeneous hq.homogeneous,?_,?_⟩
  · intro x hx hf
    obtain ⟨hz,-⟩ := hp.apply x hx hf
    rw [value_substitute]
    exact hq.everywhere _ (hp.everywhere x hx hf) hz
  · intro x hx hf
    obtain ⟨hz,he⟩ := hp.apply x hx hf
    rw [Aut.mul_asIso,Iso.trans_hom,Over.comp_left,Scheme.Hom.comp_apply,he,value_substitute]
    exact hq.describes _ (hp.everywhere x hx hf) hz

theorem Lift.parallel_X (hp : Lift F 1 p d) (hN : 3 ≤ n+1) :
    Parallel (reduce F X) (reduce F p) := by
  apply minor_test F hN
  intro x hf
  rw [value_X]
  by_cases hx : x = 0
  · rw [hx]
    intro i j
    simp
  exact cross ((hp.describes x hx hf (hp.everywhere x hx hf)).symm.trans (embedding_point F x hx hf))

end NcCubic.Paper.Polar
