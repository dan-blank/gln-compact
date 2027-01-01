import GaussianModel.Foundations.Categories.FirstLimit.LimitOperations
import GaussianModel.Foundations.Categories.Defs

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Filter Topology Function Statement Bridge
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} (Λ : LimitCategory C ξ) {E F : TameSeq C ξ} {κ : Type} [Finite κ]
  {X X' : ∀ n, SumSubobject (F.obj n) κ} {c : ℝ}

def Reaches (X : ∀ n, SumSubobject (F.obj n) κ) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∃ Z, dist Z (X n) ≤ ε ∧ c - ε ≤ dgr Z / (ξ n).exp

namespace LimitCategory

variable {Λ} {Y Y' : SumSubobject (Λ.lim.obj F) κ}

theorem HasSubobjectLimit.unique {X : ∀ n, Subobject (F.obj n)} {Y Y'} (h : Λ.HasSubobjectLimit X Y) (k : Λ.HasSubobjectLimit X Y') (s : IsSubbundle Y) (t : IsSubbundle Y') : Y = Y' :=
  auxiliaryTransform.injective (h.sum.unique k.sum (subbundle_iff.1 s) (subbundle_iff.1 t))

variable (Λ)

variable {U V : ConstSeq C}

theorem sumTo_sim (m : κ → (U ⟶ V)) : Λ.SumTo (F := V.tame ξ) (fun n => im fun i => (m i).hom n) (sim Λ.strict m) :=
  Λ.sumTo_im fun i => (ObjectProperty.ιOfLE (areConstants_le C ξ)).map (m i)

theorem dgr_sim_strict_eq_zero (m : κ → (U ⟶ V)) : dgr (sim Λ.strict m) = 0 := dgr_im_eq_zero (Λ.constant U) (Λ.constant V) _
theorem sat_sim (m : κ → (U ⟶ V)) : Sat (sim Λ.strict m) ⊤ := sat_top_of_dgr_eq_zero (Λ.constant V) (Λ.dgr_sim_strict_eq_zero m)

theorem sim_iff {Y : SumSubobject (Λ.strict.obj V) κ} :
    (∃ (U : _) (m : κ → (U ⟶ V)), sim Λ.strict m = Y) ↔ Sat Y ⊤ ∧ ∃ X, Λ.SumTo (F := V.tame ξ) X Y ∧ ∀ n, dgr (X n) = 0 := by
  refine ⟨by rintro ⟨U, m, rfl⟩; exact ⟨Λ.sat_sim m, _, Λ.sumTo_sim m, fun n => dgr_im_eq_zero (U.2.1 n) (V.2.1 n) _⟩, fun ⟨s, X, t, d⟩ => ?_⟩
  choose A f i e using fun n => exists_im (X n)
  obtain rfl := funext e
  exact ⟨⟨A, fun n => constant_of_inj (V.2.1 n) (i n) (size_im degree (i n) ▸ d n), _,
    by simpa only [size_im _ (i _)] using t.tendsto_rank_of_sumTo.eventually_le_const (lt_add_one _)⟩, fun i => ⟨(f · i)⟩, (Λ.sumTo_sim _).unique t (Λ.sat_sim _) s⟩

def constants (V : ConstSeq C) : Class (lin (Λ.strict.obj V)) where
  Mem {κ} _ Y := ∃ (U : _) (m : κ → (U ⟶ V)), sim Λ.strict m = Y
  top := Λ.sim_iff.2 ⟨sat_of_excess (by simp), _, Λ.sumTo_top, fun n => (flat (V.2.1 n)).top⟩
  inf h k := let ⟨s, _, t, d⟩ := Λ.sim_iff.1 h; let ⟨s', _, t', d'⟩ := Λ.sim_iff.1 k
    Λ.sim_iff.2 ⟨s.inf_top s', _, t.inf t', fun n => (flat (V.2.1 n)).inf (d n) (d' n)⟩
  map {_ _ _ _ f _} := fun ⟨U, m, e⟩ => ⟨U, f.app m, by simp only [← e, sim, map_im, map_app]⟩
  comap h := let ⟨s, _, t, d⟩ := Λ.sim_iff.1 h; Λ.sim_iff.2 ⟨s.comap_top _, _, t.comap _, fun n => (flat (V.2.1 n)).comap (d n)⟩

theorem isStrict_iff {Y : Subobject (Λ.strict.obj V)} : IsStrict Λ.strict Y ↔ Λ.constants V (auxiliaryTransform Y) := by
  simp only [IsStrict, ← auxiliaryTransform.injective.eq_iff (b := Y), img_top, ofSubobject_imageSubobject]
  exact exists_congr fun E => ⟨fun ⟨f, h⟩ => ⟨fun _ => f, h⟩, fun ⟨f, h⟩ => ⟨f (), h⟩⟩

theorem isStrict_back (u : κ → (U ⟶ V)) {Y} (h : Λ.constants V Y) : IsStrict Λ.strict (back (fun i => Λ.strict.map (u i)) Y) :=
  let ⟨s, _, t, d⟩ := Λ.sim_iff.1 h
  Λ.isStrict_iff.2 <| Λ.sim_iff.2 ⟨s.back _, _, (t.back fun i => (ObjectProperty.ιOfLE (areConstants_le C ξ)).map (u i)).sum,
    fun n => dgr_shf_back_eq_zero (U.2.1 n) (V.2.1 n) _ (d n)⟩

end LimitCategory
end GaussianFoundations.Cat
