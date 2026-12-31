import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Defs
import ForMathlib.Compatibility.Basic
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Main
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Exponential
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DualExponential
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LocalDuality.Family
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LocalDuality.CauchyBinet

namespace ArtinSoluble.C.Zeta.Flip.Leg
open PadicHodge Rec
variable {p : ℕ} [Fact p.Prime] (L : Leg p) (z : P.Roots p) {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ → Γ p)

def IsLinear (ψ : Rec.Char p L.𝒢 → Rec.Char p L.𝒢) (ok : Rec.Char p L.𝒢 → (Emb p L.K → ℤ) → Prop)
    (c : Rec.Char p L.𝒢 → (Emb p L.K → ℤ) → ℂ_[p]) : Prop :=
  ∀ a b : L.𝒢, ∃ (N n : ℕ) (h : Fin n → κ → Γ p → Iwasawa ℤ_[p] L.𝒢) (α : Fin n → Rec.Char p L.𝒢 → M p (Fin L.m)),
    (∀ l i, L.IsCoc (h l i)) ∧ (∀ l, IsFam (CompletedUnramifiedIntegers p L.K) (α l)) ∧
    ∀ (χ : Rec.Char p L.𝒢) (μ : Γ p → (Qp p)ˣ) (f : Iwasawa ℤ_[p] L.𝒢 →ₐ[ℤ_[p]] Qp p) k, (∀ g : L.K.fixingSubgroup, μ g = χ (L.A.gal g)) →
      (∀ g, f (Iwasawa.of _ g) = χ g) → χ a ≠ 1 → χ b ≠ L.A.eps b → L.Crit (ψ χ) k → ok χ k →
      ∑ l, (Matrix.of fun i j => expStar z μ (s i) (f ∘ h l j)).det • α l (ψ χ) -
        (((χ.toC a - 1) * (χ.toC b - L.A.eps.toC b)) ^ N * c χ k) • L.vec z (ψ χ) k 0 ∈ L.G.cob L.U ((ψ χ).on L.A.art L.U.π)

lemma Lin.wedge {n} {Y : (Γ p → ℂ_[p]) [⋀^κ]→ₗ[ℂ_[p]] M p (Fin L.m)} (cg : ∀ h h', (∀ i, ∀ g ∈ Rec.comm L.K, h i g = h' i g) → Y h = Y h')
    {x : κ → Fin n → ℂ_[p]} {e : Fin n → Γ p → ℂ_[p]} {c : κ → ℂ_[p]} {h : κ → Γ p → ℂ_[p]} (H : ∀ i, ∀ g ∈ Rec.comm L.K, ∑ t, x i t * e t g = c i * h i g) :
    Y (fun i => ∑ t, x i t • e t) = (∏ i, c i) • Y h :=
  (cg _ _ fun i g m => by rw [Finset.sum_apply]; exact H i g m).trans (Y.map_smul_univ c h)

lemma Lin.of_alt {ψ : Rec.Char p L.𝒢 → Rec.Char p L.𝒢} {ok : Rec.Char p L.𝒢 → (Emb p L.K → ℤ) → Prop} {c : Rec.Char p L.𝒢 → (Emb p L.K → ℤ) → ℂ_[p]}
    (H : ∀ a b, ∃ (N : ℕ) (Y : Rec.Char p L.𝒢 → (Γ p → ℂ_[p]) [⋀^κ]→ₗ[ℂ_[p]] M p (Fin L.m)),
    (∀ χ h h', (∀ i, ∀ g ∈ Rec.comm L.K, h i g = h' i g) → Y χ h = Y χ h') ∧
    (∀ h : κ → _, (∀ i, L.A.IsFamCocycle (h i)) → ∃ α : Rec.Char p L.𝒢 → _, IsFam (CompletedUnramifiedIntegers p L.K) α ∧ ∀ χ, L.A.Reg χ → Y χ (h · (L.A.eps / χ)) = α (ψ χ)) ∧
    ∀ χ k, L.A.Reg χ → L.Crit (ψ χ) k → ok χ k → ∃ k' h, L.A.IsExps z (L.A.eps / χ) k' s h ∧
      Y χ h - (Lin.den L a b χ ^ N * c χ k) • L.vec z (ψ χ) k 0 ∈ L.G.cob L.U ((ψ χ).on L.A.art L.U.π)) : L.IsLinear z s ψ ok c := fun a b => by
  obtain ⟨N, Y, cg, int, val⟩ := H a b
  obtain ⟨n, e, e', u, he, he', hu, star⟩ := Lin.exists_star L z a b
  obtain ⟨m, l, binet⟩ := exists_minors ℂ_[p] κ (Fin n)
  choose α fam hα using fun t => int _ fun i => he' (l t i)
  choose v vW vu using hu
  refine ⟨Fintype.card κ + N, m, fun t i => e (l t i), fun t χ => (∏ i, v (s i)) • α t χ, fun _ _ => he _,
    fun t x => Subring.mul_mem _ (iwasawaFunctionRing₂.const_mem (prod_mem fun i _ => vW (s i))) (fam t x), fun χ μ f k hμ hf na nb cr o => ?_⟩
  have reg : L.A.Reg χ := ⟨fun e => na (by rw [e]; rfl), fun e => nb (by rw [e])⟩
  obtain ⟨k', h, ex, mem⟩ := val χ k reg cr o
  simp only [smul_comm _ (∏ i, v (s i)), ← Finset.smul_sum, ← hα _ χ reg]
  rw [binet (Y χ) (e' · (L.A.eps / χ)) fun i t => expStar z μ (s i) (f ∘ e t), Lin.wedge L (cg χ) fun i => star χ μ f hμ hf na nb k' ex.wts _ _ (ex.exp i),
    smul_smul, ← Finset.prod_mul_distrib, ← Lin.den]
  simp only [← mul_assoc, vu, one_mul, Finset.prod_const, Finset.card_univ]
  rw [pow_add, mul_assoc, mul_smul, ← smul_sub]; exact Submodule.smul_mem _ _ mem

lemma Lin.exists_y {s : Fin L.m → Γ p} (hs : Rec.emb L.K ∘ s = Rec.emb L.K ∘ L.s) : ∃ y : Rec.Char p L.𝒢 → (Γ p → ℂ_[p]) [⋀^Fin L.m]→ₗ[ℂ_[p]] M p (Fin L.m),
    (∀ χ h h', (∀ i, ∀ g ∈ Rec.comm L.K, h i g = h' i g) → y χ h = y χ h') ∧
    (∀ h : Fin L.m → _, (∀ i, L.A.IsFamCocycle (h i)) → ∃ α, IsFam (CompletedUnramifiedIntegers p L.K) α ∧ ∀ χ, L.A.Reg χ → y χ (h · χ) = α χ) ∧
    ∀ χ k, L.A.Reg χ → L.Crit χ k → ∃ h, L.A.IsExps z χ k s h ∧
      y χ h - (∏ τ, ((k τ - 1).toNat.factorial : ℂ_[p]))⁻¹ • L.vec z χ k 0 ∈ L.G.cob L.U (χ.on L.A.art L.U.π) := by
  obtain ⟨f, r, b, _, ind, -⟩ := L.ind
  obtain ⟨y, hy⟩ := L.A.exists_isReciprocityClassMap z L.U ind
  obtain ⟨a, ha⟩ := hy.recip s L.v (hs ▸ L.base)
  refine ⟨fun χ => χ.toC a⁻¹ • y χ, fun χ h h' e => congrArg (χ.toC a⁻¹ • ·) (hy.congr χ h h' e), fun h c => ?_, fun χ k reg cr => ?_⟩
  · obtain ⟨α, fam, e⟩ := hy.integral h c
    exact ⟨fun χ => χ.toC a⁻¹ • α χ, fun x => Subring.mul_mem _ (iwasawaFunctionRing₂.toC_mem_iwasawa a⁻¹) (fam x), fun χ r => congrArg (χ.toC a⁻¹ • ·) (e χ r)⟩
  choose h ex using fun i => L.A.exists_isExp z cr.1 (s := s i) ((cr.2 _).2 ⟨i, (congrFun hs i).symm⟩)
  refine ⟨h, ⟨cr.1, ex⟩, ?_⟩
  have m := Submodule.smul_mem _ (χ.toC a⁻¹) (ha χ k h reg ⟨cr.1, ex⟩)
  rw [smul_sub, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, hs] at m
  rw [vec, zpow_zero, map_one, one_smul, Cover.act_one, ContinuousLinearMap.one_apply, Cover.bracket, Finset.prod_mul_distrib, smul_smul,
    inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]
  exact m

theorem dual (inj : Function.Injective (Rec.emb L.K ∘ s)) (h : Set.range (Rec.emb L.K ∘ s) = Set.range (Rec.emb L.K ∘ L.s)) :
    L.IsLinear z s (L.A.eps / ·) (fun _ _ => True) fun _ k => (∏ τ, ((k τ - 1).toNat.factorial : ℂ_[p]))⁻¹ := by
  obtain ⟨e, he⟩ : ∃ e : Fin L.m ≃ κ, Rec.emb L.K ∘ s ∘ e = Rec.emb L.K ∘ L.s :=
    ⟨(Equiv.ofInjective _ L.base.inj).trans ((Set.equivOfEq h.symm).trans (Equiv.ofInjective _ inj).symm), funext fun _ => Equiv.apply_ofInjective_symm inj _⟩
  obtain ⟨y, cg, int, val⟩ := Lin.exists_y L z he
  have reg {χ} (r : L.A.Reg χ) : L.A.Reg (L.A.eps / χ) := ⟨div_ne_one.2 r.2.symm, mt div_eq_self.1 r.1⟩
  refine Lin.of_alt L z s fun a b => ⟨0, fun χ => (y (L.A.eps / χ)).domDomCongr e, fun χ h h' k => cg _ _ _ fun i => k (e i),
    fun h c => (int _ fun i => c (e i)).imp fun α k => ⟨k.1, fun χ r => k.2 _ (reg r)⟩, fun χ k r cr _ => ?_⟩
  obtain ⟨h, ex, m⟩ := val _ k (reg r) cr
  refine ⟨k, h ∘ e.symm, ⟨ex.wts, fun i => by simpa using ex.exp (e.symm i)⟩, ?_⟩
  simpa only [pow_zero, one_mul, AlternatingMap.domDomCongr_apply, Function.comp_def, e.symm_apply_apply] using m

end ArtinSoluble.C.Zeta.Flip.Leg
