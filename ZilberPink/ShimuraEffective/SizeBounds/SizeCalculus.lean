import ZilberPink.ShimuraEffective.SizeBounds.PolynomialMaps

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective.K
open Finset SizeClosure Matrix P
attribute [local irreducible] pw

structure Sc where
  F : ℕ → ℕ
  R : ℕ
  mono : Monotone F
  le : ∀ x, Big x → pw^[99] x ≤ F x
  big : Big R
def sk (m : ℕ) {R : ℕ} (b : Big R) : Sc := ⟨ack (m + 4), R, ack_mono_right _, fun _ b => (iterate_pw_le_ack_four (two b)).trans (ack_le_ack (by omega) le_rfl), b⟩
def sA {R : ℕ} (b : Big R) : Sc := sk 2 b
namespace Sc
variable (s : Sc) {i j : ℕ}
def lv (j : ℕ) : ℕ := s.F^[j] s.R
theorem succ (j : ℕ) : s.lv (j + 1) = s.F (s.lv j) := Function.iterate_succ_apply' _ _ _
theorem bg (j : ℕ) : Big (s.lv j) := j.rec s.big fun j b => b.trans (((self_le_iterate_pw _ _).trans (s.le _ b)).trans (s.succ j).ge)
theorem st (j : ℕ) (k : ℕ) (h : k ≤ 99 := by omega) : pw^[k] (s.lv j) ≤ s.lv (j + 1) :=
  (iterate_pw_mono h _).trans ((s.le _ (s.bg j)).trans (s.succ j).ge)
theorem up (h : i ≤ j := by omega) : s.lv i ≤ s.lv j := monotone_nat_of_le_succ (s.st · 0) h
end Sc
class NatSizeBound (s : Sc) (n : ℕ) (j : outParam ℕ) : Prop where le : n ≤ s.lv j
variable {s : Sc} {i j k l m n : ℕ} {K α β γ σ τ υ ι E : Type}
theorem nb (s : Sc) (n k : ℕ) {j : ℕ} [h : NatSizeBound s n j] (l : j ≤ k := by first | decide | omega) : n ≤ s.lv k := h.le.trans (s.up l)
namespace NatSizeBound
instance lv : NatSizeBound s (s.lv j) j := ⟨le_rfl⟩
instance baseA {R : ℕ} {b : Big R} : NatSizeBound (sA b) R 0 := ⟨le_rfl⟩
instance instNbSkBase {R : ℕ} {b : Big R} : NatSizeBound (sk k b) R 0 := ⟨le_rfl⟩
section
variable [a : NatSizeBound s m i] [b : NatSizeBound s n j]
instance mul : NatSizeBound s (m * n) (max i j + 1) := ⟨(mul_le (nb s m _) (nb s n _)).trans (s.st _ 1)⟩
instance add : NatSizeBound s (m + n) (max i j + 1) := ⟨le_trans (by nlinarith [nb s m (max i j), nb s n (max i j)]) ((sq_le _).trans (s.st _ 1))⟩
instance pow : NatSizeBound s (m ^ n) (max i j + 1) := ⟨(pow_le ((nb s m _).trans (Nat.le_add_right _ _)) ((nb s n _).trans (Nat.le_add_right _ _))).trans
  (s.st _ 1)⟩
instance mx : NatSizeBound s (max m n) (max i j) := ⟨max_le (nb s m _) (nb s n _)⟩
omit b
instance fac : NatSizeBound s m.factorial (i + 1) := ⟨((Nat.factorial_le a.le).trans (fac_le _)).trans (s.st _ 1)⟩
instance sub : NatSizeBound s (m - n) i := ⟨(Nat.sub_le _ _).trans a.le⟩
instance div : NatSizeBound s (m / n) i := ⟨(Nat.div_le_self _ _).trans a.le⟩
instance rng : NatSizeBound s (range m).card i := ⟨(card_range m).trans_le a.le⟩
instance val (x : Fin m) : NatSizeBound s x.1 i := ⟨x.2.le.trans a.le⟩
theorem cg {σ : Type} {u v : Fintype σ} (e : @Fintype.card σ v = m) : NatSizeBound s (@Fintype.card σ u) i :=
  ⟨(Subsingleton.elim u v ▸ e :).trans_le a.le⟩
instance fin {_ : Fintype (Fin m)} : NatSizeBound s (Fintype.card (Fin m)) i := cg (Fintype.card_fin m)
end
instance unit {_ : Fintype Unit} : NatSizeBound s (Fintype.card Unit) 0 := cg (a := ⟨two s.big⟩) Fintype.card_unit
instance empty {_ : Fintype Empty} : NatSizeBound s (Fintype.card Empty) 0 := cg (a := ⟨two s.big⟩) Fintype.card_empty
instance bool {_ : Fintype Bool} : NatSizeBound s (Fintype.card Bool) 0 := cg (a := ⟨two s.big⟩) Fintype.card_bool
section
variable [Fintype σ] [Fintype τ] [a : NatSizeBound s (Fintype.card σ) i] [NatSizeBound s (Fintype.card τ) j]
instance prd {_ : Fintype (σ × τ)} : NatSizeBound s (Fintype.card (σ × τ)) (max i j + 1) := cg (Fintype.card_prod σ τ)
instance sm {_ : Fintype (σ ⊕ τ)} : NatSizeBound s (Fintype.card (σ ⊕ τ)) (max i j + 1) := cg (Fintype.card_sum (α := σ) (β := τ))
instance fn {_ : Fintype (τ → σ)} : NatSizeBound s (Fintype.card (τ → σ)) (max i j + 1) := by classical exact cg Fintype.card_fun
instance opt {_ : Fintype (Option σ)} : NatSizeBound s (Fintype.card (Option σ)) (max i 0 + 1) := cg (a := add (b := ⟨two s.big⟩)) Fintype.card_option
instance auxiliary_relation {p : σ → Prop} {_ : Fintype {x // p x}} : NatSizeBound s (Fintype.card {x // p x}) i := ⟨(Fintype.card_subtype_le p).trans a.le⟩
instance (priority := 100) fs (t : Finset σ) : NatSizeBound s t.card i := ⟨t.card_le_univ.trans a.le⟩
end
instance cd1 : NatSizeBound s (cd K K) 0 := ⟨two s.big (k := 1)⟩
instance cd2 : NatSizeBound s (cd ℝ ℂ) 0 := ⟨two s.big (k := 2)⟩
instance cd0 : NatSizeBound s (cd K Unit) 0 := ⟨Fintype.card_empty.trans_le (Nat.zero_le _)⟩
variable [FiniteCoordinates₂ K α] [FiniteCoordinates₂ K β] [NatSizeBound s (cd K α) i] [NatSizeBound s (cd K β) j] {_ : Fintype σ} {_ : Fintype τ} [NatSizeBound s (Fintype.card σ) k]
  [NatSizeBound s (Fintype.card τ) l]
instance cdp : NatSizeBound s (cd K (α × β)) (max i j + 1) := cg (m := cd K α + cd K β) Fintype.card_sum
instance cdf : NatSizeBound s (cd K (σ → α)) (max k i + 1) := cg (m := Fintype.card σ * cd K α) (Fintype.card_prod _ _)
instance cdm : NatSizeBound s (cd K (Matrix σ τ α)) (max k (max l i + 1) + 1) := cdf (α := τ → α)
end NatSizeBound

variable [Field K] [FiniteCoordinates₂ K α] [FiniteCoordinates₂ K β] [FiniteCoordinates₂ K γ] [FiniteCoordinates₂ K E]
variable (K β) in
class Lin [AddCommGroup β] : Prop where add : ∀ x y : β, FiniteCoordinates₂.e (K := K) (x + y) = FiniteCoordinates₂.e x + FiniteCoordinates₂.e y
variable (K E) in
class Rg [CommRing E] : Prop extends Lin K E where
  prod : ∀ {α ι : Type} [FiniteCoordinates₂ K α] {R : ℕ}, Big R → cd K α ≤ R → ∀ {t : Finset ι} {f : ι → α → E}, t.card ≤ R → (∀ i ∈ t, Pol K R (f i)) →
    Pol K (pw^[28] R) fun a => ∏ i ∈ t, f i a
  al : ∀ {R : ℕ} {z : E}, Big R → IsSmallAlgebraicNumber R z → Als K (pw^[8] R) z
  la : ∀ {R : ℕ} {z : E}, Big R → Als K R z → IsSmallAlgebraicNumber (pw^[8] R) z
instance : Rg K K where
  add _ _ := rfl
  prod _ n _ _ c h := mono (prod n c h) (iterate_pw_mono (by omega) _)
  al _ h _ := algebraicSize_mono h (self_le_iterate_pw _ _)
  la _ h := algebraicSize_mono (h ()) (self_le_iterate_pw _ _)
instance : Rg ℝ ℂ where
  add _ _ := funext fun j => by fin_cases j <;> rfl
  prod b n _ _ := polynomialMap_complex_prod b n
  al b := Als_real_iterate_pw_of_Al b
  la {R z} b h := (congrArg _ (Complex.re_add_im z)).mp (algebraicSize_add (R := pw^[4] R) (algebraicSize_mono (algebraicSize_map Complex.ofRealHom (h (0 : Fin 2))) (self_le_iterate_pw 4 R))
    (algebraicSize_mul (algebraicSize_map Complex.ofRealHom (h (1 : Fin 2))) (Al_of_mul_pow_four_eq_one b 1 (by omega) (by simp)) (two b)) ((two b).trans (self_le_iterate_pw 4 R)))
section
variable [AddCommGroup α] [AddCommGroup β] [u : Lin K α] [v : Lin K β] [Fintype σ] [Fintype τ]
instance : Lin K (α × β) := ⟨fun x y => funext (Sum.rec (congrFun (u.add x.1 y.1)) (congrFun (v.add x.2 y.2)))⟩
instance : Lin K (σ → α) := ⟨fun x y => funext fun j => congrFun (u.add (x j.1) (y j.1)) j.2⟩
instance : Lin K (Matrix σ τ α) := inferInstanceAs (Lin K (σ → τ → α))
end

end ShimuraEffective.K
