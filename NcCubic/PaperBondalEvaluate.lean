/- Values on coordinates recover powers of a bivector over any complex algebra,
including one with zero divisors. -/
module
public import NcCubic.PaperBondalExterior
public import NcCubic.DegeneracyBracket

@[expose] public noncomputable section
namespace NcCubic.Paper.Bondal.Exterior
open Degeneracy ExteriorAlgebra Module BlockRank

variable {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable [Fintype A] [DecidableEq A]

theorem coordinate_sum (v : A → R) :
    ∑ i, v i • ι R (Pi.single i (1 : R)) = ι R v := by
  simp only [← map_smul, ← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem coordinate_pair (v w : A → R) :
    expand (fun i l => v i * w l) (fun i => Pi.single i (1:R)) = ι R v * ι R w := by
  rw [← coordinate_sum v, ← coordinate_sum w, Finset.sum_mul, expand]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_smul, smul_comm (w _) (v _)]

def recover (L : M →ₗ[R] (A → R)) : Ext R M →ₗ[R] Ext R (A → R) where
  toFun q := expand (fun i l =>
      evaluate ((LinearMap.proj i).comp L) ((LinearMap.proj l).comp L) q)
    (fun i => Pi.single i (1:R))
  map_add' := by
    intro x y
    simp only [expand, evaluate, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [expand, evaluate, map_smul, RingHom.id_apply, smul_eq_mul,
      mul_smul, Finset.smul_sum]

theorem recover_pair (L : M →ₗ[R] (A → R)) (v w : M) :
    recover L (ι R v * ι R w) = (2:R) • (ι R (L v) * ι R (L w)) := by
  simp only [recover,LinearMap.coe_mk, AddHom.coe_mk, expand, evaluate, contract_pair,
    contract_single, map_sub, map_smul, smul_eq_mul, AlgHom.commutes,
    LinearMap.comp_apply, LinearMap.proj_apply, sub_smul, Finset.sum_sub_distrib]
  rw [← expand, ← expand]
  rw [coordinate_pair, coordinate_pair, anti (L w), sub_neg_eq_add, two_smul]
  rfl

theorem projected_raw_recover {k m : ℕ} (φ : Poly k m →+* R) (F : Poly k m)
    (P : Point k m R →ₗ[R] M) (L : M →ₗ[R] (A → R)) :
    recover L (map P (raw φ F)) = (2:R) • map L (map P (raw φ F)) := by
  simp only [raw, sumBiv, biv, map_sum, map_add, map_smul, map_mul, map_apply_ι,
    recover_pair, Finset.smul_sum, smul_add]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_comm (2:R)]


theorem recover_pow_zero {j : ℕ} (x : Ext R M) (L : M →ₗ[R] (A → R))
    (h : recover L x = (2:R) • map L x) (hx : x ^ j = 0) :
    (recover L x) ^ j = 0 := by
  rw [h, smul_pow, ← map_pow, hx, map_zero, smul_zero]

omit [Fintype A] [DecidableEq A] in
theorem pf_of_pow_zero {j : ℕ} (x : Ext R (A → R))
    (h : ∀ L : (A → R) →ₗ[R] (Slot j → R), recover L x = (2:R) • map L x)
    (hx : x ^ j = 0) (v : Slot j → A) :
    pf (fun i l => evaluate (LinearMap.proj i) (LinearMap.proj l) x) v = 0 := by
  let L : (A → R) →ₗ[R] (Slot j → R) := LinearMap.pi fun i => LinearMap.proj (v i)
  exact pf_id_zero (fun i l =>
    evaluate ((LinearMap.proj i).comp L) ((LinearMap.proj l).comp L) x)
    (recover_pow_zero x L (h L) hx)

variable [Algebra ℂ R]

theorem pow_zero_of_pf {j : ℕ} (x : Ext R (A → R))
    (h : recover LinearMap.id x = (2:R) • map LinearMap.id x)
    (hx : ∀ v : Slot j → A,
      pf (fun i l => evaluate (LinearMap.proj i) (LinearMap.proj l) x) v = 0) :
    x ^ j = 0 := by
  let p (i l : A) := evaluate (LinearMap.proj i) (LinearMap.proj l) x
  have hz : Fintype.card (Equiv.Perm (Slot j)) • (recover LinearMap.id x ^ j) = 0 := by
    change _ • (expand p (fun i => Pi.single i (1:R)) ^ j) = 0
    rw [← pf_sum]
    exact Finset.sum_eq_zero fun v _ => by rw [show pf p v = 0 from hx v, zero_smul]
  have hc : IsUnit ((Fintype.card (Equiv.Perm (Slot j)) : ℕ) : R) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (Fintype.card_ne_zero (α := Equiv.Perm (Slot j)))
    rw [hn]
    exact nat_units R n
  have h2 : IsUnit (2:R) := by simpa using nat_units R 1
  rw [← Nat.cast_smul_eq_nsmul R, unit_cancel hc, h, ExteriorAlgebra.map_id, AlgHom.id_apply,
    smul_pow, unit_cancel (h2.pow j)] at hz
  exact hz

theorem projected_raw_pow {k m : ℕ} (φ : Poly k m →+* R) (F : Poly k m)
    (P : Point k m R →ₗ[R] (A → R)) (j : ℕ) :
    let x := map P (raw φ F)
    x ^ j = 0 ↔ ∀ v : Slot j → A,
      pf (fun i l => evaluate (LinearMap.proj i) (LinearMap.proj l) x) v = 0 :=
  ⟨pf_of_pow_zero _ (projected_raw_recover φ F P),
    pow_zero_of_pf _ (projected_raw_recover φ F P _)⟩

end NcCubic.Paper.Bondal.Exterior
