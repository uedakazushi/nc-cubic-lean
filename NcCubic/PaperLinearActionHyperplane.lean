/- Recognition of homogeneous coordinates by incidence with hyperplanes.
A homogeneous prime containing the equations of a line and missing a
chosen coordinate is the point defined by that line. This does not
require a closed-point hypothesis. -/
module
public import NcCubic.PaperLinearActionInterface
public import NcCubic.CubicDifferential

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory Geometry Family MvPolynomial
open CanonicalHypersurface (embedding)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

theorem ambient_eq_of_relations (p : ProjectiveSpectrum (homogeneousSubmodule (Fin N) ℂ))
    (x : Fin N → ℂ) (hx : x ≠ 0) (k : Fin N) (hk : x k ≠ 0) (hk' : X k ∉ p.asHomogeneousIdeal)
    (h : ∀ i, C (x k) * X i - C (x i) * X k ∈ p.asHomogeneousIdeal) :
    p = ambientPoint x hx := by
  let I := p.asHomogeneousIdeal.toIdeal
  have : I.IsPrime := p.isPrime
  let r := Ideal.Quotient.mk I
  let c := r.comp (C : ℂ →+* Form N ℂ)
  let t := r (X k) * c (x k)⁻¹
  have htk : r (X k) ≠ 0 := fun h => hk' (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hc {a : ℂ} (ha : a ≠ 0) : c a ≠ 0 := fun e => ha (c.injective (e.trans (map_zero c).symm))
  have ht : t ≠ 0 := mul_ne_zero htk (hc (inv_ne_zero hk))
  have he : dilate (c.comp (eval x)) t = r := by
    ext
    · simp [dilate,c]
    · rename_i i
      have hm : c (x k) * r (X i) = c (x i) * r (X k) := by
        have hz : r (C (x k) * X i - C (x i) * X k) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (h i)
        rw [map_sub,map_mul,map_mul] at hz
        exact sub_eq_zero.mp hz
      rw [dilate,eval₂Hom_X',RingHom.comp_apply,eval_X]
      apply mul_left_cancel₀ (hc hk)
      rw [hm]
      calc
        _ = (c (x k) * c (x k)⁻¹) * (c (x i) * r (X k)) := by dsimp [t]; ring
        _ = _ := by rw [← map_mul,mul_inv_cancel₀ hk,map_one,one_mul]
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d q hq
  have hd := (mem_homogeneousSubmodule d _).mp hq
  rw [mem_ambientPoint _ _ hd]
  change q ∈ I ↔ _
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change r q = 0 ↔ _
  rw [← he,dilate_homogeneous _ _ hd,RingHom.comp_apply,mul_eq_zero,
    or_iff_right (pow_ne_zero _ ht)]
  exact map_eq_zero_iff c c.injective

abbrev Hyperplanes (N : ℕ) := homogeneousSubmodule (Fin N) ℂ 1

def coordinate (i : Fin N) : Hyperplanes N :=
  ⟨X i,(mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X _ _)⟩

def matrix (T : Hyperplanes N →ₗ[ℂ] Hyperplanes N) : Mat N :=
  Matrix.of fun i j => eval 0 (pderiv j (T (coordinate i)).val)

theorem matrix_eval (T : Hyperplanes N →ₗ[ℂ] Hyperplanes N) (i : Fin N) (x : Fin N → ℂ) :
    (matrix T).mulVec x i = eval x (T (coordinate i)).val := by
  rw [CubicDifferential.eval_linear
    ((mem_homogeneousSubmodule 1 _).mp (T (coordinate i)).property) x 0]
  simp only [Matrix.mulVec,dotProduct,matrix,Matrix.of_apply,mul_comm]

theorem represents_of_hyperplanes {n : ℕ} (F : Equation (n+1) ℂ) (φ : Aut (over F))
    (T : Hyperplanes (n+1) →ₗ[ℂ] Hyperplanes (n+1))
    (h : ∀ (x : Fin (n+1) → ℂ) (hx : x ≠ 0) (he : eval x F.form = 0)
      (L : Hyperplanes (n+1)), L.val ∈ (embedding F.form F.homogeneous
        (φ.asIso.hom.left (point F x hx he))).asHomogeneousIdeal ↔ eval x (T L).val = 0) :
    Represents F φ (matrix T) := by
  intro x hx he
  let p := φ.asIso.hom.left (point F x hx he)
  obtain ⟨k,hk⟩ := F.standardOpen_cover p
  have hm : X k ∉ (embedding F.form F.homogeneous p).asHomogeneousIdeal := hk
  let y := (matrix T).mulVec x
  have hk' : y k ≠ 0 := by
    rw [show y k = _ from matrix_eval T k x]
    exact fun hz => hm ((h x hx he (coordinate k)).mpr hz)
  have hy : y ≠ 0 := fun hz => hk' (congrFun hz k)
  refine ⟨hy,ambient_eq_of_relations _ y hy k hk' hm ?_⟩
  intro i
  let L := y k • coordinate i - y i • coordinate k
  have hL : L.val = C (y k) * X i - C (y i) * X k := by
    change y k • (X i : Form (n+1) ℂ) - y i • X k = _
    rw [smul_eq_C_mul,smul_eq_C_mul]
  rw [← hL,h]
  simp only [L,map_sub,map_smul,Submodule.coe_sub,Submodule.coe_smul_of_tower,
    smul_eq_C_mul,map_mul,eval_C]
  rw [← matrix_eval,← matrix_eval]
  exact sub_eq_zero.mpr (mul_comm _ _)

end NcCubic.Paper.LinearAction
