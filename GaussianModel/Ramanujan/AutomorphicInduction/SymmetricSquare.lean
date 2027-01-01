import Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.GaloisConjugate
import Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.SelfTwistInduced
-- Fact C, the kernel: if the cuspidal families of rank 3 and up are represented, so is every cuspidal family, by way of one quadratic extension.
-- Classical sources: Arthur-Clozel (automorphic induction, cuspidality criterion), Mackey.
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RankTwoByInduction
open NumberField IsDedekindDomain Filter RamanujanSelberg TransferCuspidality
open scoped Classical Pointwise

/-- Characters of `E` whose `n`-th power is not its own conjugate over `F`. -/
def MovedChars (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] : Prop := ∀ n : ℕ, 0 < n →
  ∃ c : Pl E → ℂ, IsUnitaryHeckeCharacter₂ c ∧ ∀ σ : Gal(E/F), σ ≠ 1 → ¬ ∀ᶠ u : Pl E in cofinite, ∀ u' : Pl E, u'.asIdeal = σ • u.asIdeal → c u' ^ n = c u ^ n

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem exists_free_twist (kit : CuspidalityInputs) (two : Nat.card Gal(E/F) = 2) (ch : MovedChars F E) {g : Fam E} (hg : IsCuspidalFamily g) :
    ∃ c : Pl E → ℂ, IsUnitaryHeckeCharacter₂ c ∧ ∀ σ : Gal(E/F), σ ≠ 1 → ¬ IsGaloisConjugate σ (tw c g) (tw c g) := by
  have D := kit.dec E
  by_cases self : ∀ σ : Gal(E/F), σ ≠ 1 → ¬ IsGaloisConjugate σ g g
  · refine ⟨fun _ => 1, (kit.ops E).1, fun σ hσ => ?_⟩
    have e : tw (fun _ => 1) g = g := by funext v; simp [tw]
    rw [e]; exact self σ hσ
  push Not at self
  obtain ⟨σ, hσ, conj⟩ := self
  obtain ⟨m, m0, rk⟩ := D.rankC g hg
  obtain ⟨c, hc, ne⟩ := ch m m0
  refine ⟨c, hc, fun τ hτ conj' => ne τ hτ ?_⟩
  obtain rfl : τ = σ := ((Nat.card_eq_two_iff' (1 : Gal(E/F))).1 two).unique hτ hσ
  filter_upwards [conj, conj', rk, D.nz g (D.ofCusp g hg)] with u p p' s z u' hu
  have e := congrArg Multiset.prod (p' u' hu)
  have key (m : Multiset ℂ) (x : ℂ) : (m.map (x * ·)).prod = x ^ m.card * m.prod :=
    Multiset.induction_on m (by simp) fun a m h => by rw [Multiset.map_cons, Multiset.prod_cons, h, Multiset.card_cons, Multiset.prod_cons]; ring
  simp only [tw, p u' hu, key, s] at e
  exact mul_right_cancel₀ (Multiset.prod_ne_zero z.1) e

/-- `R` is "represented". The rank of `a` does not matter. -/
theorem represented_of_higher (kit : CuspidalityInputs) (gal : IsGalois F E) (two : Module.finrank F E = 2) (c1 : C1 F E) (up : BaseChangeExists F E) (ch : MovedChars F E)
    (R : Fam F → Prop) (aut : ∀ a, R a → Aut a) (tens : ∀ a b, R a → R b → R (tensorSatake a b))
    (chr : ∀ c : Pl E → ℂ, IsUnitaryHeckeCharacter₂ c → R (automorphicInductionSatake F (sing c)))
    (big : ∀ a n, IsCuspidalFamily a → Rank a n → 3 ≤ n → R a) (part : ∀ d a, R a → IsCuspidalConstituent d a → R d)
    {a : Fam F} (ha : IsCuspidalFamily a) : R a := by
  have adj := baseChange_induction_adjunction kit
  have A := adj F E
  have D := kit.dec E
  have P := kit.pr E
  have L := kit.l0 E
  have B := kit.l1 F E
  have G := kit.l2 F E
  have autA := (kit.dec F).ofCusp a ha
  have aB := A.bc up a autA
  suffices ∃ α, R α ∧ 0 < homPoleOrder α a by
    obtain ⟨α, r, h⟩ := this
    rw [(kit.pr F).symm _ _ (aut α r) autA] at h
    exact part a α r (((kit.pr F).occ a α ha (aut α r)).2 h)
  have sumA : ∀ l : List (Fam E), (∀ d ∈ l, IsCuspidalFamily d) → Aut l.sum := by
    intro l
    induction l with
    | nil => exact fun _ => D.zero
    | cons d l ih =>
        intro h
        rw [List.sum_cons]; exact D.add _ _ (D.ofCusp d (h d (by simp))) (ih fun x hx => h x (by simp [hx]))
  obtain ⟨g, hg, pos⟩ : ∃ g, IsCuspidalFamily g ∧ 0 < homPoleOrder g (bc E a) := by
    obtain ⟨l, hl, e⟩ := D.list _ aB
    cases l with
    | nil =>
      obtain ⟨n, n0, rk⟩ := (kit.dec F).rankC a ha
      obtain ⟨v, h1, h2⟩ := ((B.rank_baseChangeSatake a n rk).and e).exists
      rw [h2] at h1; simp at h1; omega
    | cons g l => exact ⟨g, hl g (by simp), (P.occ g _ (hl g (by simp)) aB).1 ⟨hl g (by simp), l.sum, sumA l fun d hd => hl d (by simp [hd]), by simpa using e⟩⟩
  obtain ⟨m, m0, rk⟩ := D.rankC g hg
  obtain rfl | m2 : m = 1 ∨ 2 ≤ m := by omega
  · obtain ⟨c, hc, e⟩ := D.rank1 g (D.ofCusp g hg) rk
    refine ⟨_, chr c hc, ?_⟩
    rw [(A.left a (sing c) (D.ofCusp _ hc) aB).1, ← P.iso g _ (sing c) _ e (L.refl _)]
    exact pos
  obtain ⟨c, hc, free⟩ := exists_free_twist kit ((IsGalois.card_aut_eq_finrank F E).trans two) ch hg
  have hh := ((kit.ops E).2.2 g hg).2.2.1 c hc
  have cusp := ((critA kit adj F E (tw c g) hh (A.ai c1 _ (D.ofCusp _ hh))).2 gal).2 free
  have rI := B.rank_induction _ m (rk.mono fun v h => by simpa [tw] using h : Rank (tw c g) m)
  have hc' := (D.chr c hc).2.1
  refine ⟨_, tens _ _ (big _ (m * Module.finrank F E) cusp rI (by rw [two]; omega)) (chr _ hc'), ?_⟩
  choose d hd using fun σ : Gal(E/F) => G.ex σ (sing c⁻¹)
  have my := G.mackey gal _ d hd
  have twd (σ) : Aut (tensorSatake (tw c g) (d σ)) := by
    have cd := (A.conj σ _ _ (hd σ)).2 hc'
    obtain ⟨x, hx, e⟩ := D.rank1 _ (D.ofCusp _ cd) (G.rank σ _ _ 1 (hd σ) (L.rankS _))
    refine D.isoA _ _ (L.tensorIso₂ _ _ _ _ (L.refl _) (L.symm _ _ e)) ?_
    rw [L.comm, ← L.twE]; exact D.twA _ _ hx (D.ofCusp _ hh)
  have e1 : Iso (tensorSatake (tw c g) (d 1)) g := by
    refine L.trans _ _ _ (L.tensorIso₂ _ _ _ _ (L.refl _) (L.symm _ _ ((G.one _ _).1 (hd 1)))) ?_
    rw [L.comm, ← L.twE]
    filter_upwards [D.nz _ (D.ofCusp _ hc)] with v hv
    have : c v ≠ 0 := fun h => hv.1 (by simp [h])
    simp [tw, Multiset.map_map, this]
  have rest : ∀ s : Finset Gal(E/F), Aut (tensorSatake (tw c g) (∑ σ ∈ s, d σ)) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact D.isoA 0 _ ((L.rank_tensorSatake _ 0 m 0 (rk.mono fun v h => by simpa [tw] using h) (.of_forall fun _ => rfl)).mono
        fun v h => (Multiset.card_eq_zero.1 (h.trans (Nat.mul_zero m))).symm) D.zero
    | insert σ s h ih => rw [Finset.sum_insert h, L.addR]; exact D.add _ _ (twd σ) ih
  have e2 := L.tensorIso₂ (tw c g) (tw c g) _ _ (L.refl _) my
  rw [B.proj, (A.left a _ (D.isoA _ _ (L.symm _ _ e2) (rest _)) aB).1, P.iso _ _ _ _ e2 (L.refl _), ← Finset.add_sum_erase _ _ (Finset.mem_univ 1), L.addR,
    P.addL _ _ _ (twd 1) (rest _) aB, P.iso _ _ _ _ e1 (L.refl _)]
  omega

end RankTwoByInduction
