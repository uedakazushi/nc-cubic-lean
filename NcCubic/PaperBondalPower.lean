/- Alternating products of brackets are derivations in each argument.
On a basic open, clearing one denominator at a time therefore preserves
the generated ideal. No smoothness, Jacobi identity or factorial
inversion is required. -/
module
public import NcCubic.PaperBondalBounds
import NcCubic.Geometry.CanonicalImmersionBracket

@[expose] public noncomputable section
namespace NcCubic.Paper.Bondal
open Geometry AlgebraicGeometry CategoryTheory Function MvPolynomial

private theorem split_product {R : Type*} [CommRing R] {n : ℕ} (B : R → R → R)
    (v : Fin n × Bool → R) (σ : Equiv.Perm (Fin n × Bool)) (k : Fin n) (e : Bool) (a : R) :
    (∏ i, B (update v (σ (k,e)) a (σ (i,false))) (update v (σ (k,e)) a (σ (i,true)))) =
      (if e then B (v (σ (k,false))) a else B a (v (σ (k,true)))) *
        ∏ i ∈ Finset.univ.erase k, B (v (σ (i,false))) (v (σ (i,true))) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  · cases e <;> simp
  apply Finset.prod_congr rfl
  intro i hi
  have h := (Finset.mem_erase.mp hi).1
  have hn (b : Bool) : σ (i,b) ≠ σ (k,e) :=
    fun he => h (congrArg Prod.fst (σ.injective he))
  rw [update_of_ne (hn false),update_of_ne (hn true)]

variable {Z S : Scheme} {g : Z ⟶ S} (π : AlgebraicBivector g) (j : ℕ) (U : Z.Opens)

/-- A fixed argument occurs in exactly one of the bracket factors of
each permutation term, so there are precisely two Leibniz contributions. -/
theorem power_update_mul (v : Fin (j+1) × Bool → Γ(Z,U)) (i : Fin (j+1) × Bool)
    (a b : Γ(Z,U)) :
    power π j U (update v i (a*b)) =
      a * power π j U (update v i b) + b * power π j U (update v i a) := by
  unfold power
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  obtain ⟨⟨k,e⟩,rfl⟩ := σ.surjective i
  rw [split_product,split_product,split_product]
  cases e <;> simp only [Bool.false_eq_true,↓reduceIte,algebraicBivectorBracket_mul_left,
    algebraicBivectorBracket_mul_right,add_mul,mul_assoc,smul_add,mul_smul_comm]

theorem power_update_add (v : Fin (j+1) × Bool → Γ(Z,U)) (i : Fin (j+1) × Bool)
    (a b : Γ(Z,U)) :
    power π j U (update v i (a+b)) =
      power π j U (update v i a) + power π j U (update v i b) := by
  unfold power
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  obtain ⟨⟨k,e⟩,rfl⟩ := σ.surjective i
  rw [split_product,split_product,split_product]
  cases e <;> simp only [Bool.false_eq_true,↓reduceIte,algebraicBivectorBracket_add_left,
    algebraicBivectorBracket_add_right,add_mul,smul_add]

theorem power_update_zero (v : Fin (j+1) × Bool → Γ(Z,U)) (i : Fin (j+1) × Bool)
    (a : Γ(Z,U)) (ha : ∀ t, (algebraicBivectorBracket g π).bracket U a t = 0) :
    power π j U (update v i a) = 0 := by
  have ha' (t) : (algebraicBivectorBracket g π).bracket U t a = 0 :=
    ((algebraicBivectorBiderivation g π).skew U t a).trans ((congrArg Neg.neg (ha t)).trans neg_zero)
  unfold power
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨⟨k,e⟩,rfl⟩ := σ.surjective i
  rw [split_product]
  cases e <;> simp only [Bool.false_eq_true,↓reduceIte,ha,ha',zero_mul,smul_zero]

theorem power_restrict {V : Z.Opens} (h : V ≤ U) (v : Fin (j+1) × Bool → Γ(Z,U)) :
    (Z.presheaf.map (homOfLE h).op).hom (power π j U v) =
      power π j V (fun i => (Z.presheaf.map (homOfLE h).op).hom (v i)) := by
  simp only [power,map_sum,map_zsmul,map_prod]
  refine Finset.sum_congr rfl fun σ _ => congrArg (fun x => (Equiv.Perm.sign σ : ℤ) • x)
    (Finset.prod_congr rfl fun i _ => ?_)
  exact (algebraicBivectorBracket g π).restrict h _ _

/-- Extend from a chosen set of generators in one argument at a time.
The indexing type of the generators may be empty. -/
private theorem extend_slots {ι R σ : Type*} [DecidableEq ι] [Fintype ι]
    (q : σ → R) (P : (ι → R) → Prop)
    (initial : ∀ v : ι → σ, P (fun i => q (v i)))
    (step : ∀ v i, (∀ x, P (update v i (q x))) → P v) : ∀ v, P v := by
  have h (s : Finset ι) : ∀ v, (∀ i ∉ s, ∃ x, q x = v i) → P v := by
    induction s using Finset.induction_on with
    | empty =>
      intro v hv
      choose w hw using fun i => hv i (Finset.notMem_empty i)
      exact (funext hw : (fun i => q (w i)) = v) ▸ initial w
    | @insert i s _ ih =>
      intro v hv
      apply step v i
      intro a
      apply ih
      intro k hk
      by_cases e : k = i
      · subst k
        exact ⟨a,by rw [update_self]⟩
      rw [update_of_ne e]
      exact hv k (by simp [e,hk])
  exact fun v => h Finset.univ v (by simp)

/-- If b is a denominator and a = b*x, then b*D(x) = D(a) - x*D(b)
in the argument currently under consideration. The image of b is a unit. -/
private theorem power_local_mem (r : Γ(Z,U)) (I : Ideal Γ(Z,Z.basicOpen r))
    (hU : IsAffineOpen U)
    (h : ∀ v : Fin (j+1) × Bool → Γ(Z,U),
      power π j (Z.basicOpen r) (fun i => algebraMap Γ(Z,U) Γ(Z,Z.basicOpen r) (v i)) ∈ I) :
    ∀ v, power π j (Z.basicOpen r) v ∈ I := by
  have := hU.isLocalization_basicOpen r
  let f := algebraMap Γ(Z,U) Γ(Z,Z.basicOpen r)
  apply extend_slots f (fun v => power π j (Z.basicOpen r) v ∈ I) h
  intro v i hi
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (.powers r) (v i)
  have hu : IsUnit (f b) := IsLocalization.map_units Γ(Z,Z.basicOpen r) b
  change v i * f b = f a at he
  have ha := hi a
  rw [← he,power_update_mul,update_eq_self] at ha
  exact (I.unit_mul_mem_iff_mem hu).mp
    ((I.add_mem_iff_right (I.mul_mem_left (v i) (hi b))).mp ha)

theorem power_basicOpen (hU : IsAffineOpen U) (r : Γ(Z,U)) :
    (Ideal.span (Set.range (power π j U))).map (Z.presheaf.map (homOfLE (Z.basicOpen_le r)).op).hom =
      Ideal.span (Set.range (power π j (Z.basicOpen r))) := by
  let f := (Z.presheaf.map (homOfLE (Z.basicOpen_le r)).op).hom
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_))
    (Ideal.span_le.mpr ?_)
  · rintro _ ⟨v,rfl⟩
    rw [SetLike.mem_coe,Ideal.mem_comap,power_restrict]
    exact Ideal.subset_span (Set.mem_range_self _)
  · rintro _ ⟨v,rfl⟩
    apply power_local_mem π j U r _ hU _ v
    intro w
    change power π j (Z.basicOpen r) (fun i => f (w i)) ∈ _
    rw [← power_restrict]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self w))

/-- The scheme-theoretic vanishing ideal of the alternating power, on Z itself. -/
def powerIdeal : Z.IdealSheafData where
  ideal V := Ideal.span (Set.range (power π j V.1))
  map_ideal_basicOpen V := power_basicOpen π j V.1 V.2

@[simp] theorem powerIdeal_ideal (V : Z.affineOpens) :
    (powerIdeal π j).ideal V = Ideal.span (Set.range (power π j V.1)) := rfl

theorem powerIdeal_exists : ∃! D : Z.IdealSheafData, ∀ V : Z.affineOpens,
    D.ideal V = Ideal.span (Set.range (power π j V.1)) :=
  ⟨powerIdeal π j,powerIdeal_ideal π j,fun _ h => Scheme.IdealSheafData.ext (funext h)⟩

/-- In a polynomial presentation it suffices to use the images of the
variables, including when the presentation has a nonradical kernel. -/
theorem power_span_X {σ : Type*} (q : MvPolynomial σ ℂ →+* Γ(Z,U))
    (hq : Surjective q) (hc : ∀ (c : ℂ) (t : Γ(Z,U)),
      (algebraicBivectorBracket g π).bracket U (q (C c)) t = 0) :
    Ideal.span (Set.range (power π j U)) =
      Ideal.span (Set.range (fun v : Fin (j+1) × Bool → σ =>
        power π j U (fun i => q (X (v i))))) := by
  let I := Ideal.span (Set.range (fun v : Fin (j+1) × Bool → σ =>
    power π j U (fun i => q (X (v i)))))
  apply le_antisymm
  · rw [Ideal.span_le,Set.range_subset_iff]
    apply extend_slots (fun s => q (X s)) (fun v => power π j U v ∈ I)
    · exact fun v => Ideal.subset_span (Set.mem_range_self v)
    intro v i hi
    have h (p : MvPolynomial σ ℂ) : power π j U (update v i (q p)) ∈ I := by
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [power_update_zero π j U v i _ (hc c)]
        exact I.zero_mem
      | add p r hp hr =>
        rw [map_add,power_update_add]
        exact I.add_mem hp hr
      | mul_X p s hp =>
        rw [map_mul,power_update_mul]
        exact I.add_mem (I.mul_mem_left _ (hi s)) (I.mul_mem_left _ hp)
    obtain ⟨p,hp⟩ := hq (v i)
    simpa only [hp,update_eq_self] using h p
  · rw [Ideal.span_le,Set.range_subset_iff]
    exact fun _ => Ideal.subset_span (Set.mem_range_self _)

theorem power_affine_restrict {V W : Z.affineOpens} (h : W ≤ V) :
    (Ideal.span (Set.range (power π j V.1))).map (Z.presheaf.map (homOfLE h).op).hom =
      Ideal.span (Set.range (power π j W.1)) :=
  (powerIdeal π j).map_ideal h

@[simp] theorem powerIdeal_zero (g : Z ⟶ S) (j : ℕ) :
    powerIdeal (0 : AlgebraicBivector g) j = ⊥ := by
  apply Scheme.IdealSheafData.ext
  funext V
  rw [powerIdeal_ideal,Scheme.IdealSheafData.ideal_bot,Pi.bot_apply,Ideal.span_eq_bot]
  rintro _ ⟨v,rfl⟩
  simp [power]

/-- Equality on coordinate brackets in an affine presentation of each
member of a cover identifies an ideal sheaf on the whole scheme. -/
theorem powerIdeal_eq_of_span_X {ι σ : Type*} (V : ι → Z.affineOpens)
    (hV : ⨆ i, (V i).1 = ⊤) (q : ∀ i, MvPolynomial σ ℂ →+* Γ(Z,(V i).1))
    (hq : ∀ i, Surjective (q i))
    (hc : ∀ i (c : ℂ) (t : Γ(Z,(V i).1)),
      (algebraicBivectorBracket g π).bracket (V i).1 (q i (C c)) t = 0)
    (D : Z.IdealSheafData)
    (h : ∀ i, D.ideal (V i) = Ideal.span (Set.range (fun v : Fin (j+1) × Bool → σ =>
      power π j (V i).1 (fun r => q i (X (v r)))))) :
    D = powerIdeal π j := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top V hV
  exact fun i => (h i).trans (power_span_X π j (V i).1 (q i) (hq i) (hc i)).symm

end NcCubic.Paper.Bondal
