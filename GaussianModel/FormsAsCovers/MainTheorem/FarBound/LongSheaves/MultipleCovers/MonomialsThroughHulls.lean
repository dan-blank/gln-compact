import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.MonomialSplitting
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.ApproximatelyExactProduct
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.DivisorInequalitiesCertificate
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.AmbientModule

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Double

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit Filter Topology Diagonal Diagonal.Seeds Finset
open Diagonal.LatticeTranslates (spanned_le mem_spanned spanned_keeps sec_le)
open Wide (AreScalars acting)
open Second (native cover)
open Fibres.Finer (sec_congr)

variable {P E ι : Type} [Divisors P] [AddCommGroup E] {d : ℕ} [NeZero d] {X : Summit.Model P d} {h : (Summit.convex P).Convex} {μ : Torus E X} {θ ρ : ℝ} {A : Native X}
  {Γ : (P → ℝ) → A.Sub} {a b D Q W : P → ℝ}

variable (L : A.Limit) {U V : A.Sub} {s : X.self.Ring}

theorem hull_sup : L.hull (U ⊔ V) D = L.hull U D ⊔ L.hull V D := by simp only [Native.Limit.hull, LatticeTranslates.spanned, L.sup, Submodule.map_sup, iSup_sup_eq]

theorem hull_bot : L.hull ⊥ D = ⊥ := by simp only [Native.Limit.hull, LatticeTranslates.spanned, L.bot, Submodule.map_bot, iSup_bot]

theorem map_monomial (φ : E) : (L.hull V D).map (L.w (termwise X (X.self.fn (monomial μ φ)))) = L.hull (V.map (acting A (monomial μ φ))) D :=
  L.map_hull (fun _ => (Apart.commute (.of_fixed fun g => show g • termwise X (X.self.embed (μ.x φ)) = _ by rw [← map_smul, ← map_smul, μ.fixed])).map L.w) fun Z =>
    (congrArg (fun s => (L.lim Z).map (L.w s)) (termwise_fixed (μ.x φ))).trans (L.map ..)

theorem hull_monomial (φ : E) : L.hull (V.map (acting A (monomial μ φ))) D = L.hull V (D - μ.ord φ) := by
  rw [← map_monomial]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (spanned_keeps (sec_congr (F := X.self.wide) (monomial_spec μ φ).2.2))) fun v m =>
    ⟨_, spanned_keeps (sec_congr (F := X.self.wide) (monomial_spec μ (-φ)).2.2 (by simp)) m, ?_⟩
  change (L.w (termwise X (X.self.embed (μ.x φ))) * L.w (termwise X (X.self.embed (μ.x (-φ))))) v = v
  simp only [← map_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, map_one, Module.End.one_apply]

variable {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ}
  (f : Subquotient₃.ScaledKernel κ t)

abbrev Agrees (s : X.self.Ring) : Prop := Wide.Over (f.scene L.host) (L.w (termwise X (X.self.fn s))) (acting (native f L.host) s)

variable {L f} (M : (native f L.host).Limit)

theorem second_monomial {φ : E} (same : Agrees L f (monomial μ φ)) :
    M.hull (cover f L.host D (L.hull (V.map (acting A (monomial μ φ))) b)) a = M.hull (cover f L.host D (L.hull V b)) (a - μ.ord φ) := by
  rw [← hull_monomial M, ← map_monomial L]; exact congrArg (M.hull · a) (same.map (κ.S.lat D) (L.hull V b)).symm

end FormsAsCovers.Summit.Far.Double
