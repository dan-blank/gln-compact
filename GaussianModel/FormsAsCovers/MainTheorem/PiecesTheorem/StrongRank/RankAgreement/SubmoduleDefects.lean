import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Defect.RegularSubquotients
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.KoszulHomologyBound

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace FormsAsCovers.Summit.Strong.Defect
open Products (GradedSubmodules)
open Products.Rough hiding Valuation Valued exists_carry exists_tiny
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound
open Generic (Part koszul)
section
variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {d : ℕ}
  {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} (𝔸 : Axes 𝒜 d) {X Y : Part M} {a : G}

theorem koszul_sides (fin : ∀ a, elen (M.obj a) ≠ ⊤) (l : X ≤ Y) :
    koszul 𝔸 (Y.mod ⊥) a ≤ koszul 𝔸 (X.mod ⊥) a + koszul 𝔸 (Y.mod X) a ∧ koszul 𝔸 (X.mod ⊥) a ≤ koszul 𝔸 (Y.mod ⊥) a + koszul 𝔸 (Y.mod X) a := by
  have : HasLengths M := fun a => ⟨fin a⟩
  have row (Z : Part M) (a) : (forth (𝟙 M) Z).1 a = Z.row a := (forth_apply ..).trans (Submodule.map_id _)
  simp only [koszul_forth (𝔸 := 𝔸) (a := a) (f := 𝟙 M) _ fun _ _ => ⟨Rk.eq_zero le_rfl, Rk.eq_zero fun v _ => ⟨v, rfl⟩⟩]
  obtain ⟨x, y, l⟩ := And.intro (row X) (And.intro (row Y) (forth_mono (𝟙 M) l))
  generalize forth (𝟙 M) X = U, forth (𝟙 M) Y = V at x y l
  have : HasLengths (GradedSubmodules.quot U) := fun a => inferInstanceAs (Finite' K (_ ⧸ U.1 a))
  let g : Y.mod X ⟶ GradedSubmodules.step U V := GrMod.homMk (fun a => ModuleCat.ofHom ((Submodule.mapQ _ (U.1 a) .id (x a).ge).restrict fun _ ⟨v, i, e⟩ => ⟨v, (y a).ge i, e ▸ rfl⟩))
    fun _ _ s m => by rw [Generic.Part.act_mod m]; exact Generic.Part.hom_ext fun _ _ => rfl
  have null (a) : IsNull g a := by
    constructor <;> apply Rk.eq_zero
    · rintro ⟨_, v, _, rfl⟩ z; exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ((x a).le ((Submodule.Quotient.mk_eq_zero (U.1 a)).1 (congrArg Subtype.val z))))
    rintro ⟨_, v, m, rfl⟩ -; exact ⟨⟨_, v, (y a).le m, rfl⟩, rfl⟩
  have k := submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem (GradedSubmodules.proj U) V a
  rw [show pre (GradedSubmodules.proj U) ⊥ = U from GradedSubmodules.ext fun a => (U.1 a).ker_mkQ, inf_eq_right.2 l] at k
  rw [(koszul_eq (𝔸 := 𝔸) (a := a) g fun _ _ => null _).trans (submoduleKoszulLength_top_eq_sum_homology ..).symm, submoduleKoszulLength_top_mod (z := 𝔸.cen) 𝔸.mem]
  exact ⟨(ENNReal.ofReal_le_ofReal k.1).trans ENNReal.ofReal_add_le, (ENNReal.ofReal_le_ofReal k.2.1).trans ENNReal.ofReal_add_le⟩

end

variable {P K : Type} [OpField K] [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {M : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
  (𝔸 : Axes (𝕐.all.deg H) d) {X Y : Part M} {a : Deg H}

theorem koszul_regular (fin : ∀ a, elen (M.obj a) ≠ ⊤) (good : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → (𝕐.all.axes H).Good M a) (same : Transport.Same (𝕐.all.axes H) 𝔸)
    (p : Grand.Limit.IsConvex 𝔸.h.1) (q : Grand.Limit.IsConvex a.1) (l : X ≤ Y) {δ} (x : koszul 𝔸 (Generic.Part.mod ⊤ X) a ≤ δ) (y : koszul 𝔸 (Y.mod X) a ≤ δ) :
    koszul 𝔸 (Y.mod ⊥) a ≤ δ + δ ∧ koszul 𝔸 (X.mod ⊥) a ≤ δ + δ := by
  have top : koszul 𝔸 ((⊤ : Part M).mod ⊥) a = 0 := by
    rw [koszul_eq (⊤ : Part M).incl fun _ _ => ⟨Rk.eq_zero (by rintro ⟨_, v, _, rfl⟩ (rfl : v = 0); rfl), Rk.eq_zero fun v _ => ⟨⟨_, v, trivial, rfl⟩, rfl⟩⟩]
    exact Finset.sum_eq_zero fun j _ => le_zero_iff.1 ((FormsAsCovers.Summit.Prime.homol_le (𝔹 := 𝔸) M a j).trans (Rk.eq_zero (LinearMap.exact_iff.1
      (Model.isExactAt_of_good (𝔸 := 𝔸) p (fun g c => Language.good_of_noZero same.1 same.2 (good g c)) q)).le).le)
  have : koszul 𝔸 (X.mod ⊥) a ≤ δ := (koszul_sides 𝔸 (Y := ⊤) fin fun _ => le_top).2.trans (by rwa [top, zero_add])
  exact ⟨(koszul_sides 𝔸 fin l).1.trans (add_le_add this y), le_add_right this⟩

end FormsAsCovers.Summit.Strong.Defect
