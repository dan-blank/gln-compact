import ArtinConjecture.AllFields.Lifts.Classicality.Control.Hecke
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.P3_11
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.TameLevel.TameControl
open Top Top.InductionDescent₂ Classicality₂ Classicality₂.ClassicalControl
open MulAction
variable {G I I' M : Type} [Group G] [AddCommGroup M] {J H U : Subgroup G} {a s : G} {r : I → G} {r' : I' → G}

structure Reps (J H : Subgroup G) (s : G) (r : I → G) : Prop where
  mem : ∀ i, r i ∈ H
  ex : ∀ n ∈ H, ∃! i, (r i * s)⁻¹ * (n * s) ∈ J

structure IsContracting₂ (J U : Subgroup G) (s : G) : Prop where
  norm : ∀ n, s * n * s⁻¹ ∈ U ↔ n ∈ U
  con : ∀ n ∈ J, n ∈ U → s * n * s⁻¹ ∈ J

structure Pos (J U : Subgroup G) (s : G) : Prop extends IsContracting₂ J U s where
  fac : ∀ j ∈ J, ∃ n ∈ J ⊓ U, (n * s)⁻¹ * (j * s) ∈ J
  fin : (orbit J (s : G ⧸ J)).Finite

theorem IsContracting₂.one : IsContracting₂ J U 1 := ⟨by simp, by simp +contextual⟩
theorem IsContracting₂.quo (h : IsContracting₂ J U s) {x y} (hx : x ∈ U) (hy : y ∈ U) : (x * s)⁻¹ * (y * s) ∈ U := (h.1 _).1 (by simpa [mul_assoc] using mul_mem (inv_mem hx) hy)
theorem IsContracting₂.inf (h : IsContracting₂ J U s) (n) (m : n ∈ J ⊓ U) : s * n * s⁻¹ ∈ J ⊓ U := ⟨h.2 n m.1 m.2, (h.1 n).2 m.2⟩

theorem Reps.equiv (h : Reps J H s r) (k : Reps J H s r') : ∃ e : I ≃ I', ∀ i, (r' (e i) * s)⁻¹ * (r i * s) ∈ J := by
  choose f hf uf using fun i => k.2 _ (h.1 i)
  choose g hg ug using fun i => h.2 _ (k.1 i)
  have sy {x y : G} (m : x⁻¹ * y ∈ J) : y⁻¹ * x ∈ J := by simpa using inv_mem m
  exact ⟨⟨f, g, fun i => (ug _ _ (sy (hf i))).symm, fun i => (uf _ _ (sy (hg i))).symm⟩, hf⟩

theorem Reps.mul (h : Reps J H a r) (k : Reps J (J ⊓ U) s r') (le : H ≤ U) (ca : IsContracting₂ J U a) (cs : IsContracting₂ J U s) (into : ∀ n ∈ J ⊓ U, a * n * a⁻¹ ∈ H) :
    Reps J H (a * s) fun i : I × I' => r i.1 * (a * r' i.2 * a⁻¹) := by
  refine ⟨fun i => mul_mem (h.1 _) (into _ (k.1 _)), fun n m => ?_⟩
  have e (x y) : (x * (a * y * a⁻¹) * (a * s))⁻¹ * (n * (a * s)) = (y * s)⁻¹ * ((x * a)⁻¹ * (n * a) * s) := by group
  have q (i) := ca.quo (le (h.1 i)) (le m)
  obtain ⟨i, hi, ui⟩ := h.2 n m
  obtain ⟨j, hj, uj⟩ := k.2 _ ⟨hi, q i⟩
  simp only [e]
  refine ⟨(i, j), hj, fun ⟨x, y⟩ z => ?_⟩
  obtain rfl := ui x (by simpa [mul_assoc] using J.mul_mem (k.1 y).1 (cs.2 _ z (cs.quo (k.1 y).2 (q x))))
  rw [uj y z]

theorem Pos.exists_reps (h : Pos J U s) : ∃ (I : Type) (_ : Fintype I) (r : I → G), Reps J (J ⊓ U) s r ∧
    ∀ {M : Type} [AddCommGroup M] (F : G → M), (∀ x, ∀ k ∈ J, F (x * k) = F x) → hs J s F = ∑ i, F (r i * s) := by
  have ex (x : orbit J (s : G ⧸ J)) : ∃ n ∈ J ⊓ U, QuotientGroup.mk (n * s) = x.1 :=
    let ⟨j, e⟩ := x.2; (h.fac j j.2).imp fun _ => .imp_right fun k => (QuotientGroup.eq.2 k).trans e
  choose r m e using ex
  have := h.fin.fintype
  refine ⟨_, this, r, ⟨m, fun n m => ?_⟩, fun F hF => ?_⟩
  · simp only [← QuotientGroup.eq, e]; exact ⟨⟨_, ⟨n, m.1⟩, rfl⟩, rfl, fun _ e => Subtype.ext e⟩
  · rw [hs, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]; simp only [← e, out_inv hF]

theorem Reps.sum_eq [Fintype I] [Fintype I'] (h : Reps J H s r) (k : Reps J H s r') {F : G → M} (hF : ∀ x, ∀ k ∈ J, F (x * k) = F x) : ∑ i, F (r i * s) = ∑ i, F (r' i * s) :=
  let ⟨e, m⟩ := h.equiv k; Fintype.sum_equiv e _ _ fun i => by rw [← hF (r' _ * s) _ (m i), mul_inv_cancel_left]

theorem Reps.integral [Fintype I] (R : Reps J (J ⊓ U) s r) (c : IsContracting₂ J U s) {F : G → M} (hF : ∀ x, ∀ k ∈ J, k ∈ U → F (x * k) = F x)
    (fin : (Function.support fun n : U ⧸ J.subgroupOf U => F (s * n.out)).Finite) :
    ∑ᶠ n : U ⧸ J.subgroupOf U, ∑ i, F (n.out * (r i * s)) = ∑ᶠ n : U ⧸ J.subgroupOf U, F (s * n.out) := by
  have all {s} (c : IsContracting₂ J U s) : Reps J U s fun n : U ⧸ J.subgroupOf U => s * n.out * s⁻¹ := ⟨fun n => (c.1 _).2 n.out.2, fun n m =>
    (existsUnique_congr fun x => by
      conv_lhs => rw [← QuotientGroup.out_eq' x, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      simp [mul_assoc]).1 (existsUnique_eq (a' := (QuotientGroup.mk ⟨_, c.quo U.one_mem m⟩ : U ⧸ J.subgroupOf U)))⟩
  have P := (all .one).mul R le_rfl .one c (by simp)
  simp only [one_mul, inv_one, mul_one] at P
  obtain ⟨e, m⟩ := P.equiv (all c)
  have eq (i) : F (s * (e i).out) = F (i.1.out * (r i.2 * s)) := by rw [← hF _ _ (m i) (c.quo ((all c).1 _) (P.1 i))]; simp [mul_assoc]
  conv_rhs => rw [← finsum_comp_equiv e, finsum_curry (fun i => F (s * (e i).out)) (fin.preimage e.injective.injOn)]
  simp only [eq, finsum_eq_sum_of_fintype]

end ArtinAllFields.GaloisLifts.TameLevel.TameControl
