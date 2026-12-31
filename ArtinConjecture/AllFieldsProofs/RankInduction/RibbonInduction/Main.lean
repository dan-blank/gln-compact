import ArtinConjecture.AllFields.EveryField.RankInduction.GaloisRibbon
import ArtinConjecture.AllFields.EveryField.RankInduction.GaloisDerivations
import ArtinConjecture.AllFields.EveryField.RankInduction.Exchange
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RibbonLadderExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {𝔜 : Chain O A}
  {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)} {𝔩 : Ideal (𝔹 O D)}

theorem galois_congr {n : ℕ} {V W : ℕ → Ideal (𝔹 O D)} {m : ℕ} (e : V m = W m) (𝔶 : Ideal (𝒰 O D.K n)) (b : ℕ) (S : D.K.Lev) :
    galois V 𝔶 b S m = galois W 𝔶 b S m := by
  simp only [galois, e]

theorem into_zero {V : ℕ → Ideal (𝔹 O D)} (hV : IsLocal V 𝔩) :
    Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S 0 := fun a n b h => by
  filter_upwards [((𝔜.base a n).eventually_isUnobstructed).filter_mono high_le] with S U
  unfold Into
  rw [(hV.ribbon U h.le).zero]
  exact fun x _ => trivial

theorem into_one (H : LadderSegmentFamilies 𝔜 I) {V : ℕ → Ideal (𝔹 O D)} (hV : IsLocal V 𝔩) :
    Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S 1 := fun a n b h => by
  filter_upwards [((𝔜.base a n).eventually_isUnobstructed).filter_mono high_le, H.family h] with S U F
  unfold Into
  rw [F.one, (hV.ribbon U h.le).one]

theorem isLocal_limit {V : ℕ → Ideal (𝔹 O D)} (h : ∀ m, ∃ W, IsLocal W 𝔩 ∧ ∀ k ≤ m, V k = W k) : IsLocal V 𝔩 := by
  obtain ⟨W₁, hW₁, e₁⟩ := h 1
  refine
    { prime := hW₁.prime
      zero := by rw [e₁ 0 (Nat.zero_le _)]; exact hW₁.zero
      one := by rw [e₁ 1 le_rfl]; exact hW₁.one
      anti := ?_
      mul := ?_
      cancel := ?_
      flat := ?_
      ge := ?_
      flatAt := ?_ }
  · intro i j hij
    obtain ⟨W, hW, e⟩ := h j
    rw [e i hij, e j le_rfl]
    exact hW.anti hij
  · intro m r
    obtain ⟨W, hW, e⟩ := h (m + 1)
    rw [e m (Nat.le_succ m), e (m + 1) le_rfl]
    exact hW.mul m r
  · intro m
    obtain ⟨W, hW, e⟩ := h m
    rw [e m le_rfl]
    exact hW.cancel m
  · intro m r hr
    obtain ⟨W, hW, e⟩ := h (m + 1)
    rw [e 1 (by omega)] at hr
    rw [e m (Nat.le_succ m)]
    exact hW.flat m r hr
  · intro m
    obtain ⟨W, hW, e⟩ := h m
    rw [e m le_rfl]
    exact hW.ge m
  · intro m r hr
    obtain ⟨W, hW, e⟩ := h (m + 1)
    rw [e 1 (by omega)] at hr
    rw [e m (Nat.le_succ m)]
    exact hW.flatAt m r hr

theorem always_forall (H : LadderSegmentFamilies 𝔜 I) {V : ℕ → Ideal (𝔹 O D)} (hV : IsLocal V 𝔩)
    (hm : ∀ m, Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m) :
    Always A fun a n b S => ∀ m, Into (I a n b S) V (𝔜.pt a n) b S m := fun a n b h => by
  have hu := ((𝔜.base a n).eventually_isUnobstructed).filter_mono (high_le (A := A))
  filter_upwards [hu, H.family h, H.level h, (far_isLevel (A := A)).filter_mono high_le] with S U F L hS m
  have hlarge : ∀ᶠ T in high A, T.Large := mem_inf_of_right (mem_principal_self _)
  obtain ⟨T, ⟨⟨⟨hT, UT⟩, hST⟩, hTL⟩, hTm⟩ :=
    ((((((far_isLevel (A := A)).filter_mono high_le).and hu).and ((far_ge hS.1).filter_mono high_le)).and hlarge).and (hm m h)).exists
  have G := hV.ribbon U h.le
  have ebt : blockTriangularIdeal O D n b S ≤ galois V (𝔜.pt a n) b S m := le_trans le_sup_left (ArtinAllFields.EF.le_sat G.prime)
  have e0 : rel₀ O n S ≤ hecke (galois V (𝔜.pt a n) b S m) :=
    le_trans (le_trans (le_trans le_sup_left le_sup_left) (rels_le (S := S) (b := b))) (Ideal.comap_mono ebt)
  have eT : I a n b T m ≤ hecke (galois V (𝔜.pt a n) b S m) :=
    le_trans hTm (Ideal.comap_mono (hV.galois_anti U UT hST h.le m))
  unfold Into
  rw [(L T hT.1 hTL hST).2 m]
  refine Ideal.span_le.2 fun r hr => ?_
  obtain ⟨u, hu, hur⟩ := hr
  have hur' := sup_le eT e0 hur
  rw [Ideal.mem_comap, map_mul] at hur'
  rw [F.one] at hu
  exact G.cancel m _ _ hu hur'

end ArtinAllFieldsProofs.RibbonLadderExistence
