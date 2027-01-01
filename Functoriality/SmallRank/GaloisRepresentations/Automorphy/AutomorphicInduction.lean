import Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.InducedRepresentation
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CyclicCharacter
import Functoriality.SmallRank.Assembly.GaloisComparison.Consistency
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m n l : ℕ} [Fact l.Prime]
theorem ForAlmostAllPrimes₂.smul {p : Ideal Zb → Prop} (h : ForAlmostAllPrimes₂ p) (g : G) : ForAlmostAllPrimes₂ fun P => p (g • P) :=
  h.imp fun _ h P hP o => h _ (max_smul g hP) fun q hq hp m => o q hq hp
    (Same.nat (k := ⊥) ⟨g⁻¹, Gal_bot _, (inv_smul_smul g P).symm⟩ m)
theorem ForAlmostAllPrimes₂.all {I : Type} (s : Finset I) {p : I → Ideal Zb → Prop} (h : ∀ i, ForAlmostAllPrimes₂ (p i)) :
    ForAlmostAllPrimes₂ fun P => ∀ i ∈ s, p i P := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, fun _ _ _ => by simp⟩
  | insert a s _ ih => exact ((h a).and ih).mono fun _ _ h => by simpa using h
def Rot (m : ℕ) (T : Multiset ℂ) : Prop := ∀ ζ : ℂ, ζ ^ m = 1 → T.map (· * ζ) = T
def Stab (m : ℕ) (L M : Fld) (t : Ideal Zb → Multiset ℂ) : Prop :=
  ForAlmostAllPrimes₂ fun P => ∀ φ, IsFrob L P φ → φ ∉ Gal M → Rot m (t P)
theorem deg_pow (W : WeilDeligneTheory.T.Weil) (X : Pt) {g} (hg : g ∈ X.W) (j : ℕ) : deg X.k X.P (g ^ j) = j * deg X.k X.P g := by
  induction j with
  | zero => simpa using ((W.ker X 1 (one_mem _)).1).2 (one_mem _)
  | succ j ih => rw [pow_succ, W.mul X _ (pow_mem hg j) _ hg, ih]; push_cast; ring
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m n l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G}
def emb (k : Fld) (j : Qb →+* ℂ) (g : G) : k →+* ℂ := (j.comp (g : Qb →+* Qb)).comp (algebraMap k Qb)
theorem frob_conj (S : T.SatRes) {k : Fld} (fd : FiniteDimensional ℚ k) {s : G}
    (hs : ∀ g, g ∈ Gal k ↔ s * g * s⁻¹ ∈ Gal k) {P : Ideal Zb} (hP : P.IsMaximal) {φ} (h : IsFrob k P φ) :
    IsFrob k (s • P) (s * φ * s⁻¹) := by
  have q : GaloisComparison.qq k (s • P) = GaloisComparison.qq k P :=
    (S.2.1 (ptP k fd P hP) (ptP k fd _ (max_smul s hP)) s 0 rfl hs (by simp [Unr])).2
  refine ⟨(hs φ).1 h.1, fun x => ?_⟩
  rw [show Nat.card _ = _ from q, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [smul_sub, smul_smul, mul_assoc, smul_pow', GaloisComparison.qq] using h.2 (s⁻¹ • x)
variable (X : Ctx) (S : T.SatRes)
include X
include S
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m n l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G}
theorem frob_phi (W : WeilDeligneTheory.T.Weil) {k : Fld} (fd : FiniteDimensional ℚ k) {P} (hP : P.IsMaximal) {φ : G}
    (hφ : IsFrob k P φ) : Phi k P ∈ Gal k ∧ φ * Phi k P ∈ LocalInertiaGroup k P := by
  let X := ptP k fd P hP
  have p := W.phi X
  have m1 : φ ∈ X.W := Subgroup.subset_closure hφ
  exact ⟨((W.le X).2 p.1).2, ((W.ker X _ (mul_mem m1 p.1)).1).1 (by
    rw [W.mul X _ m1 _ p.1, ((W.ker X φ m1).2).2 hφ, p.2.1]; rfl)⟩
theorem exists_fr (W : WeilDeligneTheory.T.Weil) {k : Fld} (fd : FiniteDimensional ℚ k) (ι : Ql l ≃+* ℂ) {R : Rep n (Ql l)}
    (h : IsHom (Gal k) R) (u : ForAlmostAllPrimes₂ fun P => Unram k P R) : ∃ t, HasFr k ι R t ∧ ∀ P, 0 ∉ t P := by
  refine ⟨fun P => ((R (Phi k P)).val.map ι.toRingHom).charpoly.roots, u.mono fun P hP u => ⟨u, fun φ hφ => ?_⟩,
    fun P h0 => ?_⟩
  · let X := ptP k fd P hP
    have p := W.phi X
    have m1 : φ ∈ X.W := Subgroup.subset_closure hφ
    have := u _ (((W.ker X _ (mul_mem m1 p.1)).1).1 (by rw [W.mul X _ m1 _ p.1, ((W.ker X φ m1).2).2 hφ, p.2.1]; rfl))
    rw [h _ hφ.1 _ ((W.le X).2 p.1).2] at this
    rw [h.inv hφ.1, inv_eq_of_mul_eq_one_right this, ← Matrix.charpoly_map]
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
      IsAlgClosed.card_roots_eq_natDegree).symm
  · have := Polynomial.isRoot_of_mem_roots h0
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det] at this
    simp at this
    exact (Matrix.isUnits_det_units (R (Phi k P))).ne_zero this
variable (X : Ctx) (S : T.SatRes)
include X
theorem exists_chi (hm : m.Prime) (hF : TR F) (hE : ImaginaryQuadratic E₀) (c : TensorProductLifting.Cyc m F F' E₀ σ) :
    ∃ χ : Gal (F ⊔ E₀) →* ℂˣ, ∀ g, χ g = 1 ↔ (g : G) ∈ Gal (F' ⊔ E₀) := by
  obtain ⟨_, _, -⟩ := X.K.cmf F E₀ hF hE
  obtain ⟨_, _, -⟩ := X.K.cmf F' E₀ c.tr hE
  obtain ⟨ξ, x1, x2, x3⟩ := c.hom
  obtain ⟨τ, η, C⟩ := X.cyc (F ⊔ E₀) (F' ⊔ E₀) m ξ (σ ⟨1, hm.one_lt⟩) hm c.le (x1.mono Gal_sup_le_left)
    (fun g hg => by rw [x2 g (Gal_sup_le_left hg), mem_Gal_sup, and_iff_left (Gal_sup_le_right hg)])
    (c.mem _) (by simp [x3])
  exact C.eta.imp fun _ h => h.1
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G}
def ix (x : Fin (1 * m)) : Fin m := (finProdFinEquiv.symm x).2
theorem index_injective : Function.Injective (ix (m := m)) := fun x y h =>
  finProdFinEquiv.symm.injective (Prod.ext (Subsingleton.elim _ _) h)
theorem ix_finProdFinEquiv (a : Fin 1) (i : Fin m) : ix (finProdFinEquiv (a, i)) = i := by simp [ix]
theorem gl_one_mul_val (a b : GL (Fin 1) (Ql l)) : (a * b).val 0 0 = a.val 0 0 * b.val 0 0 := by simp [Matrix.mul_apply]
theorem IsIndN.app {L M : Fld} {r : Rep 1 (Ql l)} {R : Rep (1 * m) (Ql l)} (h : IsIndN L M σ r R) {g} (hg : g ∈ Gal L)
    (x y) : (R g).val x y = if (σ (ix x))⁻¹ * g * σ (ix y) ∈ Gal M then
      (r ((σ (ix x))⁻¹ * g * σ (ix y))).val 0 0 else 0 := by
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [h g hg, ix_finProdFinEquiv, ix_finProdFinEquiv, Subsingleton.elim a 0, Subsingleton.elim b 0]
theorem ind_ex (hm : 0 < m) (hE : ImaginaryQuadratic E₀) (c : TensorProductLifting.Cyc m F F' E₀ σ) {r : Rep 1 (Ql l)}
    (hr : IsRepQ (Gal (F' ⊔ E₀)) r) : ∃ R, IsIndN (F ⊔ E₀) (F' ⊔ E₀) σ r R ∧ IsRepQ (Gal (F ⊔ E₀)) R := by
  let A : G → Matrix (Fin (1 * m)) (Fin (1 * m)) (Ql l) := fun g => Matrix.of fun x y =>
    if (σ (ix x))⁻¹ * g * σ (ix y) ∈ Gal (F' ⊔ E₀) then (r ((σ (ix x))⁻¹ * g * σ (ix y))).val 0 0 else 0
  have mul : ∀ g ∈ Gal (F ⊔ E₀), ∀ h, A (g * h) = A g * A h := fun g hg h => by
    obtain ⟨π, hπ⟩ := c.exists_perm_conj_mem_gal_iff hm hg
    ext i k : 2
    have p := (hπ (ix i) _).2 rfl
    rw [Matrix.mul_apply, Finset.sum_eq_single (finProdFinEquiv (0, π (ix i))) (fun j _ hj => by
      simp only [A, Matrix.of_apply]
      rw [if_neg (by rw [hπ]; exact fun e => hj (index_injective (by rw [ix_finProdFinEquiv, e]))), zero_mul]) (by simp)]
    simp only [A, Matrix.of_apply, ix_finProdFinEquiv, if_pos p]
    have e : (σ (ix i))⁻¹ * (g * h) * σ (ix k) =
        ((σ (ix i))⁻¹ * g * σ (π (ix i))) * ((σ (π (ix i)))⁻¹ * h * σ (ix k)) := by group
    rw [e]
    simp only [mul_mem_cancel_left p]
    split_ifs with x
    · rw [hr.1 _ p _ x, gl_one_mul_val]
    · simp
  have one : A 1 = 1 := by
    ext i j : 2
    simp only [A, Matrix.of_apply, c.diag (one_mem _), Matrix.one_apply, index_injective.eq_iff]
    by_cases h : i = j
    · subst h; simp [hr.1.one]
    · simp [h, Ne.symm h]
  have v : ∀ g ∈ Gal (F ⊔ E₀), (toGL (A g)).val = A g := fun g hg => toGL_val
    ⟨⟨A g, A g⁻¹, by rw [← mul g hg, mul_inv_cancel, one], by rw [← mul _ (inv_mem hg), inv_mul_cancel, one]⟩, rfl⟩
  have fM : FiniteDimensional ℚ ↥(F' ⊔ E₀) := fd_sup c.tr.1 hE.fd
  refine ⟨fun g => toGL (A g), fun g hg a i b j => ?_, fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [v g hg, Subsingleton.elim a 0, Subsingleton.elim b 0]; simp only [A, Matrix.of_apply, ix_finProdFinEquiv]
  · rw [Units.val_mul, v _ ha, v _ hb, v _ (mul_mem ha hb), mul a ha]
  · refine ContinuousOn.congr (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => fun g₀ _ =>
      ContinuousAt.continuousWithinAt ?_) v
    have cc : Continuous fun g : G => (σ (ix i))⁻¹ * g * σ (ix j) := by fun_prop
    by_cases h : (σ (ix i))⁻¹ * g₀ * σ (ix j) ∈ Gal (F' ⊔ E₀)
    · have n := (isOpen_Gal (F' ⊔ E₀)).mem_nhds h
      refine (ContinuousAt.comp (f := fun g : G => (σ (ix i))⁻¹ * g * σ (ix j))
        ((continuousOn_pi.1 (continuousOn_pi.1 hr.2 0) 0).continuousAt n) cc.continuousAt).congr ?_
      filter_upwards [cc.continuousAt.preimage_mem_nhds n] with g hg
      exact (if_pos hg).symm
    · have n := (isClosed_Gal (F' ⊔ E₀)).isOpen_compl.mem_nhds h
      refine (continuousAt_const (y := (0 : Ql l))).congr ?_
      filter_upwards [cc.continuousAt.preimage_mem_nhds n] with g hg
      exact (if_neg hg).symm
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G}
theorem exists_g {k : Fld} {j j' : Qb →+* ℂ} (h : j'.comp (algebraMap k Qb) = j.comp (algebraMap k Qb)) :
    ∃ g ∈ Gal k, ∀ x, j (g x) = j' x := by
  obtain ⟨s, hs⟩ := aut_ext j j'
  let _ := j.toAlgebra
  let c : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.ofRingEquiv (f := s) (by simp)
  have e : ∀ x, j (c.restrictNormal Qb x) = j' x := fun x => (AlgEquiv.restrictNormal_commutes c Qb x).trans (hs x)
  exact ⟨_, fun x => j.injective ((e x).trans (RingHom.congr_fun h x)), e⟩
variable (X : Ctx) (S : T.SatRes)
include X S
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G}
theorem cyc_up (c : TensorProductLifting.Cyc m F F' E₀ σ) {F₁ : Fld} (h : TR F₁) (le : F ≤ F₁) {σ' : Fin m → G}
    (hσ : ∀ i, σ' i ∈ Gal (F₁ ⊔ E₀) ∧ (σ' i)⁻¹ * σ i ∈ Gal (F' ⊔ E₀)) : TensorProductLifting.Cyc m F₁ (F₁ ⊔ F') E₀ σ' := by
  obtain ⟨ξ, x1, x2, x3⟩ := c.hom
  have s := solStep_sup h.1 c.sol
  rw [sup_eq_left.2 le] at s
  refine ⟨s, h.sup c.tr, fun j => (hσ j).1, ξ, x1.mono (gal_anti le), fun g hg => ?_, fun j => ?_⟩
  · rw [x2 g (gal_anti le hg), mem_Gal_sup, and_iff_right hg]
  · have a := gal_anti le (Gal_sup_le_left (hσ j).1)
    have := (x2 _ (mul_mem (inv_mem a) (c.coset_rep_mem_gal_base j))).2 (Gal_sup_le_left (hσ j).2)
    rw [x1 _ (inv_mem a) _ (c.coset_rep_mem_gal_base j), x1.inv a, inv_mul_eq_one] at this
    rw [this, x3]
variable (X : Ctx) (S : T.SatRes)
include X S
end AutomorphicRepresentationsGL
end
end
