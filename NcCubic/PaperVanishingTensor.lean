/- Polynomial covariant tensors on the punctured affine cone.
Coefficients are taken modulo equality on tangent vectors, including
in degree zero. -/
module

public import NcCubic.PaperVanishingMinor
public import NcCubic.PaperVanishingExtension

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {r n p : ℕ} (Z : Variety r n)

structure Args (p : ℕ) where
  x : Z.Point
  v : Fin p → Vec r
  mem : ∀ i, v i ∈ tangent x

abbrev Value (p : ℕ) := Z.Args p → ℂ

instance valueModule (p : ℕ) : Module (S r) (Z.Value p) :=
  Module.compHom (Z.Value p) (RingHom.pi fun a : Z.Args p => eval a.x.coord)

theorem smul_value (f : S r) (u : Z.Value p) (a : Z.Args p) :
    (f • u) a = eval a.x.coord f * u a := rfl

theorem torsion_free (u : Z.Value p)
    (h : ∀ a : Idx r, ∃ k : ℕ, (X a : S r)^k • u = 0) : u = 0 := by
  ext y
  obtain ⟨a,ha⟩ := Function.ne_iff.mp y.x.ne
  obtain ⟨k,hk⟩ := h a
  have he := congrFun hk y
  rw [smul_value,map_pow,eval_X] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ha)

theorem killed (f : S r) (hf : f ∈ Z.ideal.toIdeal) (u : Z.Value p) : f • u = 0 := by
  ext y
  rw [smul_value,RingHom.mem_ker.mp (y.x.vanish hf),zero_mul]
  rfl

def expansion (p : ℕ) : ((Fin p → Idx r) → S r) →ₗ[S r] Z.Value p where
  toFun c a := ∑ j, eval a.x.coord (c j) * ∏ i, a.v i (j i)
  map_add' c d := by
    ext a
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' f c := by
    ext a
    simp [smul_value,Finset.mul_sum,mul_assoc]

abbrev tensors (p : ℕ) := (Z.expansion p).range

instance tensorFinite (p : ℕ) : Module.Finite (S r) (Z.tensors p) :=
  Module.Finite.range _

def scalars : S r →ₗ[S r] Z.Value 0 where
  toFun f a := eval a.x.coord f
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' f g := funext fun a => map_mul (eval a.x.coord) f g

theorem scalars_range : Z.scalars.range = Z.tensors 0 := by
  ext u
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨fun _ => f,?_⟩
    ext a
    simp [expansion,scalars]
  · rintro ⟨f,rfl⟩
    refine ⟨f default,?_⟩
    ext a
    simp [expansion,scalars]
    exact congrArg (fun I => eval a.x.coord (f I)) (Subsingleton.elim _ _)

theorem scalars_ker : Z.scalars.ker = Z.ideal.toIdeal := by
  ext f
  constructor
  · intro hf
    apply Z.detect
    intro x
    exact congrFun (LinearMap.mem_ker.mp hf) ⟨x,fun i => i.elim0,fun i => i.elim0⟩
  · intro hf
    apply LinearMap.mem_ker.mpr
    exact funext fun a => RingHom.mem_ker.mp (a.x.vanish hf)

theorem tensor_depth_zero :
    (↑(n+1) : ℕ∞) ≤ Module.depth (S r) (origin r) (Z.tensors 0) := by
  rw [← Z.scalars_range,← Module.depth_eq_depth_of_linearEquiv _ Z.scalars.quotKerEquivRange,
    Z.scalars_ker]
  exact Z.ci_depth

end NcCubic.Paper.LowTwist.Variety
