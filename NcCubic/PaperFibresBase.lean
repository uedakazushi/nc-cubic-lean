/- Identifying the weighted base cut out by the sum of the cubic
coordinates. The weight-three-only quotient is ordinary projective space. -/
module
public import NcCubic.PaperFibresWeighted

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres
open BlockRank Log MvPolynomial
variable {k m : ℕ}

theorem scale_cubic (a : ℂ) (z : Values k 0) : scale a z = a^3 • z := by
  funext i
  cases i with
  | inl i => exact Fin.elim0 i
  | inr i => rfl

def ordinary (k : ℕ) : WeightedSpace k 0 → Projectivization ℂ (Values k 0) :=
  Quotient.lift (fun z : { z : Values k 0 // z ≠ 0 } => Projectivization.mk ℂ z.val z.property)
    (by
      rintro x y ⟨a,_,ha⟩
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨a^3,(scale_cubic a y.val).symm.trans ha⟩)

theorem ordinary_bijective (k : ℕ) : Function.Bijective (ordinary k) := by
  constructor
  · intro x y
    induction x using point_induction with
    | h x hx =>
      induction y using point_induction with
      | h y hy =>
        intro e
        obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ hx hy).mp e
        obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 3)
        refine (point_eq hx hy).mpr ⟨b,?_,by rw [scale_cubic,hb,ha]⟩
        intro hz
        apply hx
        rw [← ha, ← hb, hz, zero_pow (by decide : 3 ≠ 0), zero_smul]
  · intro y
    induction y with
    | h z hz => exact ⟨point z hz,rfl⟩

def ordinaryEquiv (k : ℕ) : WeightedSpace k 0 ≃ Projectivization ℂ (Values k 0) :=
  Equiv.ofBijective _ (ordinary_bijective k)

def sumActive (z : Values k m) : ℂ := ∑ s, z (.inr s)

def forgetLast (z : Values (k+1) m) : Values k m := fun i => z (lastBlock k m (.inl i))

def complete (z : Values k m) : Values (k+1) m :=
  Sum.elim z (fun _ => -sumActive z) ∘ (lastBlock k m).symm

@[simp] theorem complete_inl (z : Values k m) (i : Base k m) :
    complete z (lastBlock k m (.inl i)) = z i := by simp [complete]

@[simp] theorem complete_last (z : Values k m) :
    complete z (.inr (Fin.last k)) = -sumActive z := by
  rw [← lastBlock_last,complete,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

@[simp] theorem complete_zero : complete (0 : Values k m) = 0 := by
  ext i
  rw [complete,Function.comp_apply]
  cases (lastBlock k m).symm i <;> simp [sumActive]

@[simp] theorem forgetLast_complete (z : Values k m) : forgetLast (complete z) = z :=
  funext (complete_inl z)

theorem complete_ne_zero {z : Values k m} (hz : z ≠ 0) : complete z ≠ 0 := by
  intro h
  exact hz (by rw [← forgetLast_complete z,h]; rfl)

theorem sumActive_split (z : Values (k+1) m) :
    sumActive z = sumActive (forgetLast z) + z (.inr (Fin.last k)) := by
  rw [sumActive, Fin.sum_univ_castSucc]
  simp [sumActive,forgetLast]

@[simp] theorem sumActive_complete (z : Values k m) : sumActive (complete z) = 0 := by
  rw [sumActive_split, forgetLast_complete, complete_last,add_neg_cancel]

theorem complete_forgetLast {z : Values (k+1) m} (h : sumActive z = 0) :
    complete (forgetLast z) = z := by
  rw [sumActive_split] at h
  funext i
  obtain ⟨j,rfl⟩ := (lastBlock k m).surjective i
  rcases j with j|⟨⟩
  · exact complete_inl _ _
  · rw [lastBlock_last,complete_last,neg_eq_iff_add_eq_zero]
    exact h

theorem sumActive_scale (a : ℂ) (z : Values k m) : sumActive (scale a z) = a^3 * sumActive z := by
  simp [sumActive,scale,weight,Finset.mul_sum]

theorem forgetLast_scale (a : ℂ) (z : Values (k+1) m) :
    forgetLast (scale a z) = scale a (forgetLast z) := by
  funext i
  cases i <;> simp [forgetLast,scale,weight]

theorem complete_scale (a : ℂ) (z : Values k m) :
    complete (scale a z) = scale a (complete z) := by
  apply Eq.trans _ (complete_forgetLast (z := scale a (complete z))
    (by rw [sumActive_scale, sumActive_complete, mul_zero]))
  rw [forgetLast_scale,forgetLast_complete]

def embedBase (k m : ℕ) : WeightedSpace k m → WeightedSpace (k+1) m :=
  Quotient.lift (fun z : { z : Values k m // z ≠ 0 } =>
    point (complete z.val) (complete_ne_zero z.property))
    (by
      rintro x y ⟨a,ha,h⟩
      exact (point_eq _ _).mpr ⟨a,ha,by rw [← complete_scale,h]⟩)

theorem embedBase_injective : Function.Injective (embedBase k m) := by
  intro x y
  induction x using point_induction with
  | h x hx =>
    induction y using point_induction with
    | h y hy =>
      intro e
      obtain ⟨a,ha,h⟩ := (point_eq (complete_ne_zero hx) (complete_ne_zero hy)).mp e
      rw [← complete_scale] at h
      exact (point_eq _ _).mpr ⟨a,ha,by simpa using congrArg forgetLast h⟩

theorem embedBase_range (z : Values (k+1) m) (hz : z ≠ 0) :
    point z hz ∈ Set.range (embedBase k m) ↔ sumActive z = 0 := by
  constructor
  · rintro ⟨x,h⟩
    induction x using point_induction with
    | h w hw =>
      obtain ⟨a,_,ha⟩ := (point_eq hz (complete_ne_zero hw)).mp h.symm
      rw [← ha,sumActive_scale, sumActive_complete,mul_zero]
  · intro h
    have hw : forgetLast z ≠ 0 := by
      intro he
      apply hz
      rw [← complete_forgetLast h, he,complete_zero]
    exact ⟨point _ hw, (point_eq (complete_ne_zero hw) hz).mpr
      ⟨1,one_ne_zero,by rw [scale_one,complete_forgetLast h]⟩⟩

theorem sumActive_values {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    (x : Space k m) : sumActive (values (system f) x) = eval x F := by
  simp [sumActive, values, system, hsum]

theorem complete_values {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hsum : F = ∑ s, part f s) (x : Space (k+1) m) (hx : eval x F = 0) :
    complete (values (truncated f) x) = values (system f) x := by
  have ht : forgetLast (values (system f) x) = values (truncated f) x := by
    ext i
    simp [forgetLast,values,truncated_eq]
  rw [← ht,complete_forgetLast ((sumActive_values hsum x).trans hx)]

theorem base_on_cubic {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    (x : Space (k+1) m) (hx : eval x F = 0) (hne : x ≠ 0) :
    (projectiveMap (truncated f) (weight_truncated hf) (Projectivization.mk ℂ x hne)).map
      (embedBase k m) =
      projectiveMap (system f) (weight_system hf) (Projectivization.mk ℂ x hne) := by
  change (partialPoint (values (truncated f) x)).map (embedBase k m) =
    partialPoint (values (system f) x)
  rw [← complete_values hsum x hx]
  by_cases h : values (truncated f) x = 0
  · rw [h,complete_zero,partialPoint_zero,partialPoint_zero]
    rfl
  rw [partialPoint_of_ne h,partialPoint_of_ne (complete_ne_zero h)]
  rfl

end NcCubic.Paper.Fibres
