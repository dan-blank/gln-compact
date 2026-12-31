import ArtinConjecture.GaloisFields.Families.ComplexIndependence.FiniteLevel
import ArtinConjecture.GaloisFields.Families.ComplexIndependence.MatrixHomotopy
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam Matrix Filter
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainHomotopyLifting
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem matrixHomotopic_congr {A : Type} [CommRing A] {a b : ℕ → ℕ} {d : MatrixDifferentials a A} {d' : MatrixDifferentials b A} {u v u' v' : GradedMatrixMaps a b A}
    (h : MatrixHomotopic d d' u v) (e : ∀ i, u i = u' i) (e' : ∀ i, v i = v' i) : MatrixHomotopic d d' u' v' := funext e ▸ funext e' ▸ h

theorem liftNC_one {R M : Type} [CommRing R] [Monoid M] (w : R) (h : ∀ x y, Commute ((RingHom.id R) x) ((1 : M →* R) y)) :
    MonoidAlgebra.liftNCRingHom (RingHom.id R) (1 : M →* R) h (MonoidAlgebra.single 1 w) = w := by
  simp [MonoidAlgebra.liftNCRingHom]

theorem comp_eval {R S T : Type} [Semiring R] [Semiring S] [Semiring T] (f : S →+* T) (g : R →+* S) {x : R} {y : S} {z : T}
    (h1 : g x = y) (h2 : f y = z) : f.comp g x = z := by rw [RingHom.comp_apply, h1, h2]

theorem resS_algebraMap₂ (o : c.O) : levelAlgebraAugmentation D c n (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o) = o := by
  change levelAlgebraAugmentation D c n (MonoidAlgebra.single 1 (algebraMap c.O (WeightIwasawaAlgebra D c) o)) = o
  unfold levelAlgebraAugmentation
  refine comp_eval _ _ (liftNC_one (algebraMap c.O (WeightIwasawaAlgebra D c) o) _) ?_
  refine comp_eval _ _ (AlgHom.commutes _ o) ?_
  exact liftNC_one o _

theorem openIdeal_inf {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (ha : IsOpenLevelIdeal n 𝔞) (hb : IsOpenLevelIdeal n 𝔟) : IsOpenLevelIdeal n (𝔞 ⊓ 𝔟) := by
  obtain ⟨⟨k, hk⟩, k', hk'⟩ := ha
  obtain ⟨⟨l, hl⟩, l', hl'⟩ := hb
  refine ⟨⟨max k l, Ideal.pow_mem_of_pow_mem _ hk (le_max_left _ _), Ideal.pow_mem_of_pow_mem _ hl (le_max_right _ _)⟩,
    max k' l', le_inf ?_ ?_⟩
  · exact (Ideal.pow_le_pow_right (le_max_left _ _)).trans hk'
  · exact (Ideal.pow_le_pow_right (le_max_right _ _)).trans hl'

theorem openIdeal_top : IsOpenLevelIdeal (D := D) (c := c) n ⊤ := ⟨⟨0, trivial⟩, 0, le_top⟩

variable (D c n) in
abbrev OpenIdealIndex : Type := {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n) // IsOpenLevelIdeal n 𝔞}

theorem sep (hc : IwasawaCompleteForOpenIdeals) (x y : LevelWeightDiamondAlgebra D c n) (h : ∀ 𝔞 : OpenIdealIndex D c n, Ideal.Quotient.mk 𝔞.1 x = Ideal.Quotient.mk 𝔞.1 y) :
    x = y :=
  (hc B D c n (fun 𝔞 => Ideal.Quotient.mk 𝔞.1 x) fun _ _ h => Ideal.Quotient.factor_mk h x).unique (fun _ => rfl)
    fun 𝔞 => (h 𝔞).symm

theorem sep_mat (hc : IwasawaCompleteForOpenIdeals) {ι κ : Type} (M M' : Matrix ι κ (LevelWeightDiamondAlgebra D c n))
    (h : ∀ 𝔞 : OpenIdealIndex D c n, M.map (Ideal.Quotient.mk 𝔞.1) = M'.map (Ideal.Quotient.mk 𝔞.1)) : M = M' :=
  Matrix.ext fun i j => sep hc _ _ fun 𝔞 => congrFun (congrFun (h 𝔞) i) j

theorem limit (hc : IwasawaCompleteForOpenIdeals) (hF : OpenFin) {κ : Type} [Finite κ]
    (P : ∀ 𝔞 : OpenIdealIndex D c n, (κ → LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) → Prop)
    (hmono : ∀ (𝔞 𝔟 : OpenIdealIndex D c n) (h : 𝔟.1 ≤ 𝔞.1) x, P 𝔟 x → P 𝔞 fun k => Ideal.Quotient.factor h (x k))
    (hne : ∀ 𝔞, ∃ x, P 𝔞 x) : ∃ s : κ → LevelWeightDiamondAlgebra D c n, ∀ 𝔞 : OpenIdealIndex D c n, P 𝔞 fun k => Ideal.Quotient.mk 𝔞.1 (s k) := by
  choose y hy using hne
  have : Nonempty (OpenIdealIndex D c n) := ⟨⟨⊤, openIdeal_top⟩⟩
  have : IsDirected (OpenIdealIndex D c n) (· ≥ ·) := ⟨fun a b => ⟨⟨a.1 ⊓ b.1, openIdeal_inf a.2 b.2⟩, (inf_le_left : a.1 ⊓ b.1 ≤ a.1),
    (inf_le_right : a.1 ⊓ b.1 ≤ b.1)⟩⟩
  let U : Ultrafilter (OpenIdealIndex D c n) := Ultrafilter.of atBot
  have ev_le : ∀ 𝔞 : OpenIdealIndex D c n, ∀ᶠ 𝔟 in (U : Filter (OpenIdealIndex D c n)), 𝔟 ≤ 𝔞 := fun 𝔞 =>
    Ultrafilter.of_le atBot (eventually_le_atBot 𝔞)
  let pr : ∀ 𝔞 𝔟 : OpenIdealIndex D c n, κ → LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1 := fun 𝔞 𝔟 =>
    if h : 𝔟.1 ≤ 𝔞.1 then fun k => Ideal.Quotient.factor h (y 𝔟 k) else 0
  have : ∀ 𝔞 : OpenIdealIndex D c n, ∃ x, ∀ᶠ 𝔟 in (U : Filter (OpenIdealIndex D c n)), pr 𝔞 𝔟 = x := fun 𝔞 => by
    have := (hF B D c n 𝔞.1 𝔞.2).2
    obtain ⟨x, hx⟩ := Ultrafilter.eq_pure_of_finite (U.map (pr 𝔞))
    refine ⟨x, ?_⟩
    have h : {z | z = x} ∈ U.map (pr 𝔞) := by rw [hx]; exact rfl
    exact h
  choose x hx using this
  have hP : ∀ 𝔞, P 𝔞 (x 𝔞) := fun 𝔞 => by
    obtain ⟨𝔟, h1, h2⟩ := ((ev_le 𝔞).and (hx 𝔞)).exists
    have := hmono 𝔞 𝔟 h1 _ (hy 𝔟)
    simp only [pr, dif_pos (show 𝔟.1 ≤ 𝔞.1 from h1)] at h2
    rwa [← h2]
  have hcomp : ∀ (𝔞 𝔞' : OpenIdealIndex D c n) (h : 𝔞.1 ≤ 𝔞'.1) k, Ideal.Quotient.factor h (x 𝔞 k) = x 𝔞' k := by
    intro 𝔞 𝔞' h k
    obtain ⟨𝔟, ⟨h1, h2⟩, h3⟩ := (((ev_le 𝔞).and (hx 𝔞)).and (hx 𝔞')).exists
    simp only [pr, dif_pos (show 𝔟.1 ≤ 𝔞.1 from h1)] at h2
    simp only [pr, dif_pos (show 𝔟.1 ≤ 𝔞'.1 from (show 𝔟.1 ≤ 𝔞.1 from h1).trans h)] at h3
    rw [← h2, ← h3]
    exact Ideal.Quotient.factor_comp_apply _ _ _
  choose s hs using fun k => (hc B D c n (fun 𝔞 => x 𝔞 k) fun 𝔞 𝔞' h => hcomp 𝔞 𝔞' h k).exists
  exact ⟨s, fun 𝔞 => by rw [funext fun k => hs k 𝔞]; exact hP 𝔞⟩

variable {a b : ℕ → ℕ}
theorem finite_sigma {m : ℕ} (hb : ∀ i, m < i → b i = 0) (e : ℕ → ℕ) :
    Finite ((i : ℕ) × Fin (b i) × Fin (e i)) :=
  Finite.of_surjective (fun s : (i : Fin (m + 1)) × Fin (b i.val) × Fin (e i.val) => (⟨s.1.val, s.2⟩ : (i : ℕ) × Fin (b i) × Fin (e i)))
    fun ⟨i, x⟩ => by
      by_cases h : m < i
      · exact absurd (lt_of_lt_of_eq x.1.2 (hb i h)) (Nat.not_lt_zero _)
      · exact ⟨⟨⟨i, by omega⟩, x⟩, rfl⟩

theorem map_factor {ι κ : Type} {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔟 ≤ 𝔞) (M : Matrix ι κ (LevelWeightDiamondAlgebra D c n)) :
    (M.map (Ideal.Quotient.mk 𝔟)).map (Ideal.Quotient.factor h) = M.map (Ideal.Quotient.mk 𝔞) :=
  Matrix.ext fun i j => Ideal.Quotient.factor_mk h _

variable {W0 : BasicWeightData D}

theorem mx_opB_eq_map_opM (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (ω : OperatorIndex D c W0 n) (i : ℕ) :
    mx (opB C n 𝔞 ω) i = (opM C n ω i).map (Ideal.Quotient.mk 𝔞) := by
  unfold opB Cx.opA
  exact mx_toCCHom_apply _ _ i

end ArtinGaloisProofs.CochainHomotopyLifting
