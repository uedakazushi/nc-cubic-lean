/- A tuple of local functions of weights dᵢ defines an Euler
contraction of degree ∑ dᵢ under a change of trivialization. -/
module
public import NcCubic.PaperLogSectionsEuler
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections

variable {K R M : Type} [CommRing K] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module K M] [Module R M] (D : Derivation K R M)
    {p : ℕ} (d : Fin (p+1) → ℕ) (q : Fin (p+1) → R)

def euler (d : Fin (p+1) → ℕ) (q : Fin (p+1) → R) : ⋀[R]^p M :=
  eulerWedge (fun i => (D (q i),(d i : R) * q i))

theorem leibniz_change (u v : R) (h : u * v = 1) (n : ℕ) (f : R) :
    D (u^n * f) = u^n • (D f + ((n : R) * f) • (v • D u)) := by
  rw [D.leibniz,smul_add,D.leibniz_pow]
  congr 1
  cases n with
  | zero => simp
  | succ n =>
    rw [← Nat.cast_smul_eq_nsmul R]
    simp only [smul_smul,Nat.add_sub_cancel,pow_succ]
    congr 1
    rw [mul_assoc (u^n) u,← mul_assoc u, mul_comm u (_ * f), mul_assoc _ u v,h]
    ac_rfl

theorem euler_scale (u v : R) (h : u * v = 1) :
    euler D d (fun i => u ^ d i * q i) = u ^ (∑ i, d i) • euler D d q := by
  let b (i : Fin (p+1)) := (D (q i), (d i : R) * q i)
  have he : (fun i => (D (u^d i * q i),(d i : R) * (u^d i * q i))) =
      fun i => u ^ d i • ((b i).1 + (b i).2 • (v • D u), (b i).2) := by
    funext i
    apply Prod.ext
    · exact leibniz_change D u v h _ _
    · exact mul_left_comm _ _ _
  rw [euler,he,eulerWedge_mul,eulerWedge_shear,Finset.prod_pow_eq_pow_sum]
  rfl

end NcCubic.Paper.Log.Sections
