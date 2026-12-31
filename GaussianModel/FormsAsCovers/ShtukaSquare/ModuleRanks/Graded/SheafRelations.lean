import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.ApproximateGeneratorBounds
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FreeModulesThick
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.TranslationsTwists
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.ConstantProducts
import GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Separation

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule
open FormsAsCovers.Blur.True (Polarised)
open Grand.Variety (ev od late commute_evenEmbedding_oddEmbedding)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal
variable {Λ W ι κ : Type} [Ring Λ] [AddCommGroup W] [Module Λ W] [Fintype κ] {G : Gauge Λ}

def unshared : Set Site := (Set.range fun s => even (odd (even s)))ᶜ

section
variable {R : Type} [Sections R] (const : consts R →+* Module.End Λ W) {𝓡 : Graded ℚ R} {Y : Space R}

theorem lies_odd (c : R) : Lies unshared (od c) := (Grand.Variety.lies_range_odd_oddEmbedding c).mono (by rintro _ ⟨u, rfl⟩; simp [unshared])

def lin (c : κ → consts R) : (κ → W) →ₗ[Λ] W := ∑ i, const (c i) ∘ₗ .proj i

theorem lin_apply (c : κ → consts R) (w) : lin const c w = ∑ i, const (c i) (w i) := by simp [lin]
theorem lin_left (d) (c : κ → consts R) (w) : const d (lin const c w) = lin const (d * c ·) w := by simp [lin_apply]
theorem lin_right (d) (c : κ → consts R) (w) : lin const (c · * d) w = lin const c (const d <| w ·) := by simp [lin_apply]

def IsConstantStable (U : Submodule Λ (κ → W)) : Prop := ∀ ⦃c : consts R⦄, Lies unshared c.1 → ∀ w ∈ U, (const c <| w ·) ∈ U

def rel (π : ℚ → ℚ → R → consts R) (D : ι → ℚ) (q : ι → κ → R) (U : ι → Submodule Λ (κ → W)) (t : ℚ) : Submodule Λ W :=
  ⨆ r, (U r).map (lin const fun i => π (t - D r) t (od (q r i)))

abbrev tensorSubquotient (π : ℚ → ℚ → R → consts R) (A B : ℚ → Submodule Λ W) : SubquotientModule₂ ℚ R Λ := ⟨W, fun a b s => const (π a b (ev s)), A, B⟩

abbrev onU (π : ℚ → ℚ → R → consts R) (J : Site ↪ Site) (U : Submodule Λ (κ → W)) (B : ℚ → Submodule Λ (κ → W)) : SubquotientModule₂ ℚ R Λ :=
  ⟨κ → W, fun a b s => (const (π a b (moveHom J s))).compLeft κ, fun _ => U, B⟩

def moveConsts (J : Site ↪ Site) : consts R →+* consts R :=
  ((moveHom J).comp (consts R).subtype).codRestrict _ fun c => let ⟨g, e⟩ := exists_move_eq J c.1; Set.mem_of_eq_of_mem e (CField.smul_const g c.2)

def HasConsts (𝓡 : Graded ℚ R) : Prop := ∀ c ∈ consts R, c ∈ 𝓡.sec 0

theorem HasConsts.move (h : HasConsts 𝓡) (J) {a s} (m : s ∈ 𝓡.sec a) : moveHom J s ∈ 𝓡.sec a := by
  obtain ⟨g, e⟩ := exists_move_eq J s
  obtain ⟨θ, k⟩ := exists_swap_const g fun _ : Unit => s
  have := 𝓡.mul_mem (𝓡.mul_mem (h _ θ.1.2) m) (h _ θ⁻¹.1.2)
  rwa [k (), mul_assoc, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, mul_one, zero_add, add_zero, ← e] at this

theorem IsLow.twist {N : SubquotientModule₂ ℚ R Λ} {Z Z' : Set ℚ} (e : ℚ) (l : ∀ g ∈ Z, g + e ∈ Z') : IsLow Y 𝓡 G Z N → IsLow Y 𝓡 G Z' (N.twist e) :=
  fun ⟨_, _, k, h⟩ => ⟨_, _, Finset.forall_mem_image.2 fun g m => l g (k g m), h.twist e⟩

theorem IsLow.mono {N : SubquotientModule₂ ℚ R Λ} {Z 𝓡₀} (l : 𝓡₀ ≤ 𝓡) : IsLow Y 𝓡 G Z N → IsLow Y 𝓡₀ G Z N := fun ⟨_, _, k, h⟩ => ⟨_, _, k, h.mono l⟩

end

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {ν ν' : ℝ} {τ τ' a b : ℚ} {𝓡 𝓡₀ : Graded ℚ X.Lim} {π π' : ℚ → ℚ → X.Lim → consts X.Lim}
  {const : consts X.Lim →+* Module.End Λ W} {s : X.Lim} {D : ι → ℚ} {q q' : ι → κ → X.Lim} {U : ι → Submodule Λ (κ → W)} {ρ : SubquotientModule₂ ℚ X.Lim Λ → ℝ≥0∞}
set_option maxHeartbeats 800000

def lift (J : Site ↪ Site) : Site ↪ Site := (TestsBoundedBy.halves.symm.toEmbedding.trans (J.sumMap (.refl _))).trans TestsBoundedBy.halves.toEmbedding

@[simp] theorem lift_even (J s) : lift J (even s) = even (J s) := by simp [lift, even]
@[simp] theorem lift_odd (J s) : lift J (odd s) = odd s := by simp [lift, odd]

section
variable (h : IsModel X ν τ 𝓡 π) (full : HasConsts 𝓡)
include h

theorem model_off (m : s ∈ 𝓡.sec (b - a)) (l : Lies (Set.range fun s => odd (even s))ᶜ s) : Lies unshared (π a b s).1 := by
  obtain ⟨T, -, lies⟩ := h.lies
  refine (lies m l).mono ?_
  rintro _ (⟨u, n, rfl⟩ | ⟨u, -, rfl⟩) ⟨v, e⟩
  exacts [n ⟨v, even.injective e⟩, by simp at e]

include full

theorem model_ev (m : s ∈ 𝓡.sec (b - a)) : Lies unshared (π a b (ev s)).1 :=
  model_off h (full.move even m) ((Grand.Variety.lies_ev s).mono (by rintro _ ⟨u, rfl⟩; simp))

theorem model_move (J) (m : s ∈ 𝓡.sec (b - a)) : π a b (moveHom J s) = moveConsts (lift J) (π a b s) := by
  obtain ⟨T, -, lies⟩ := h.lies
  obtain ⟨S, count, l⟩ := exists_lies s
  obtain ⟨g, e⟩ := GaussianFoundations.Site.exists_extend count J.injective.injOn
  have m' := full.move J m
  rw [moveHom_apply, move_eq J l e] at m' ⊢
  exact Subtype.ext ((h.copy g m m').trans (move_eq _ (lies m l) (by rintro _ (⟨u, k, rfl⟩ | ⟨u, -, rfl⟩); exacts [by simp [e u k], by simp])).symm)

theorem thick_onU {U : Submodule Λ (κ → W)} (shut : IsConstantStable const U) {J : Site ↪ Site} (off : ∀ s t, odd (even s) ≠ J t) {m : ℝ≥0} (l : .ofReal (ν / X.tower.v) * G U ⊥ ≤ m) :
    (onU const π J U ⊥).Thick 𝓡 G X.geometry.toSpace {0} m := by
  have lies (c : consts X.Lim) : Lies unshared (moveConsts (lift J) c).1 := (lies_move _ (Nominal.lies c.1)).mono <| by
    rintro _ ⟨u, -, rfl⟩; obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := TestsBoundedBy.even_or_odd u <;> simp [unshared, off]
  let ρ : consts X.Lim →+* Module.End Λ U := .mk' ⟨⟨fun c => ((const (moveConsts (lift J) c)).compLeft κ).restrict (shut (lies c)), by ext; simp⟩, fun _ _ => by ext; simp; rfl⟩
    fun _ _ => by ext; simp; rfl
  have thick := h.thick_free (G := G) (m := m) ρ (by rwa [G.top_bot_subtype])
  have rep := h.isRep.comp (Graded.maps_hom (𝓢 := 𝓡) (p := id) (moveHom J) (full.move J))
  refine SubquotientModule₂.Covers.thick thick ⟨fun _ => U.subtype, ⟨thick.1, ⟨⟨fun x y => ?_, fun x y => ?_⟩, fun a b s m => shut (model_move h full J m ▸ lies _), SubquotientModule₂.stable_bot⟩,
    fun {_ ξ} _ => mem_sup_left ξ.2, fun _ m => congrArg Subtype.val m, fun {a b s ξ} m _ => ?_⟩, fun _ => G.eq_zero (le_sup_of_le_left (map_subtype_top U).ge)⟩
  · exact (congrArg (fun c => (const c).compLeft κ) (rep.add x y)).trans (by rw [map_add]; rfl)
  · exact (congrArg (fun c => (const c).compLeft κ) (rep.mul x y)).trans (by rw [map_mul]; rfl)
  · dsimp only; rw [model_move h full J m]; exact sub_self _

theorem over_modl_const_top_bot : (tensorSubquotient const π ⊤ ⊥).Over 𝓡 :=
  ⟨(h.isRep.comp (Graded.maps_hom (𝓢 := 𝓡) (p := id) ev (full.move even))).map const, SubquotientModule₂.stable_top, SubquotientModule₂.stable_bot⟩

theorem lin_comm {D} {q : κ → X.Lim} (mem : ∀ i, q i ∈ 𝓡.sec D) (m : s ∈ 𝓡.sec (b - a)) (w) :
    const (π a b (ev s)) (lin const (fun i => π (a - D) a (od (q i))) w) = lin const (fun i => π (b - D) b (od (q i))) (const (π (a - D) (b - D) (ev s)) <| w ·) := by
  have j (i t) : od (q i) ∈ 𝓡.sec (t - (t - D)) := by simpa using! full.move odd (mem i)
  have k : ev s ∈ 𝓡.sec (b - a) := full.move even m
  rw [lin_left, ← lin_right]; congr 2; ext1 i
  rw [← h.isRep.mul (j i b) (by simpa), ← h.isRep.mul k (j i a), (commute_evenEmbedding_oddEmbedding ..).eq]

variable (shut : ∀ r, IsConstantStable const (U r)) (mem : ∀ r i, q r i ∈ 𝓡.sec (D r))
include shut mem

theorem over_rel : (tensorSubquotient const π ⊤ (rel const π D q U)).Over 𝓡 := (over_modl_const_top_bot h full).mod SubquotientModule₂.stable_top <| .iSup fun r => by
  rintro a b s m _ ⟨w, x, rfl⟩; exact ⟨_, shut r (model_ev h full (by simpa using m)) w x, (lin_comm h full (mem r) m w).symm⟩

end

theorem coker_onU (h : IsModel X ν τ 𝓡 π) (full : HasConsts 𝓡) {U : Submodule Λ (κ → W)} (shut : IsConstantStable const U) {m : ℝ≥0} (l : .ofReal (ν / X.tower.v) * G U ⊥ ≤ m) {𝔞}
    (sub : 𝔞 ⊆ 𝓡.all) (t) : G (U.map ((const (π t t 1)).compLeft κ)) ((onU const π (odd.trans odd) U ⊥).ideal 𝔞 (fun _ => U) t) ≤
      m * X.geometry.G (X.geometry.Γ t) (idealInDegree X.geometry.toSpace 𝔞 t) := by
  have := thick_ideal (N := onU const π (odd.trans odd) U ⊥) (𝔞 := {(0, 1)}) (thick_onU h full shut (by simp) l) (Set.singleton_subset_iff.2 𝓡.one_mem) sub t
  rw [SubquotientModule₂.ideal_singleton, idealInDegree, iSup_singleton] at this
  simpa only [sub_zero, map_one, Rat.cast_zero, Space.im, Space.times_one] using this

theorem moveHom_odd (s : X.Lim) : moveHom (odd.trans odd) s = od (od s) := (Grand.Variety.move_move' ..).symm

theorem rel_narrow [Fintype ι] (h : IsModel X ν τ 𝓡 π) (full : HasConsts 𝓡) (shut : ∀ r, IsConstantStable const (U r)) (mem : ∀ r i, q r i ∈ 𝓡.sec (D r)) {m : ℝ≥0}
    (l : ∀ r, .ofReal (ν / X.tower.v) * G (U r) ⊥ ≤ m) {e : ι → ℚ} {N : ι → X.Lim} (mN : ∀ r, N r ∈ 𝓡.sec (e r)) (t) :
    G (rel const π D q U t) (rel const π (D + e) (fun r i => q r i * od (N r)) U t) ≤ m * ∑ r, X.geometry.G (X.geometry.Γ (t - D r : ℚ)) (X.geometry.im (N r) ((t - D r : ℚ) - e r)) := by
  rw [Finset.mul_sum]
  refine (G.iSup_le_sum ..).trans (Finset.sum_le_sum fun r _ => ?_)
  have := coker_onU h full (shut r) (l r) (𝔞 := {(e r, N r)}) (Set.singleton_subset_iff.2 (mN r)) (t - D r)
  rw [SubquotientModule₂.ideal_singleton, idealInDegree, iSup_singleton] at this
  have j (i) : od (q r i) ∈ 𝓡.sec (t - (t - D r)) := by simpa using! full.move odd (mem r i)
  refine le_trans (G.mono ?_ ?_) ((G.map_le (lin const fun i => π (t - D r) t (od (q r i))) ..).trans this)
  · rintro _ ⟨w, x, rfl⟩; exact ⟨_, ⟨w, x, rfl⟩, (lin_right ..).symm.trans (by simp only [h.isRep.mul_one (j _)])⟩
  rintro _ ⟨_, ⟨w, x, rfl⟩, rfl⟩
  refine mem_iSup_of_mem r ⟨w, x, .trans (congrArg (lin const · w) (funext fun i => ?_)) (lin_right ..)⟩
  rw [← h.isRep.mul (j i) (by simpa only [sub_sub_cancel] using full.move _ (mN r)), moveHom_odd, map_mul, sub_sub]; rfl

variable (rank : IsRank 𝓡₀ ρ) (le : 𝓡₀ ≤ 𝓡) (full : HasConsts 𝓡) (shut : ∀ r, IsConstantStable const (U r)) (mem : ∀ r i, q r i ∈ 𝓡.sec (D r))
include rank le full shut mem

end FormsAsCovers.Blur.ModuleRanks.Layer
