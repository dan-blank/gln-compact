import GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Corner
import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.DeepLevels

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Function Set
open Grand.Variety (ev od commute_evenEmbedding_oddEmbedding exists_move_on)
open scoped ENNReal

section
variable {R Λ V V' ι Ω 𝔻 : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] (G : Gauge Λ)

theorem len_iSup (X : ι → Submodule Λ V) (Z) : G (⨆ i, X i) Z = ⨆ S : Finset ι, G (⨆ i : S, X i) Z := by
  rw [iSup_eq_iSup_finset, G.iSup_left (X := fun S : Finset ι => ⨆ i ∈ S, X i) (Monotone.directed_le fun _ _ l => biSup_mono fun _ m => Finset.mem_of_subset l m)]; simp only [iSup_subtype']

theorem len_eq_sub {X Z : Submodule Λ V} (h : G Z ⊥ ≠ ∞) : G X Z = G (Z ⊔ X) ⊥ - G Z ⊥ := by rw [G.sup_left, sup_bot_eq, ENNReal.add_sub_cancel_left h]

variable [OpField R] [Module R V] [SMulCommClass R Λ V] [AddCommGroup 𝔻]

def relations (Γ : 𝔻 → Submodule Λ V) (b : ι → 𝔻) (P : ι → R) (D : 𝔻) : Submodule Λ V := ⨆ l, (Γ (D - b l)).map (DistribSMul.toLinearMap Λ V (od (P l)))

theorem relations_smul {Γ : 𝔻 → Submodule Λ V} {b P} {s : R} {D D' ξ} (h : ∀ {D' ξ}, ξ ∈ Γ D' → ev s • ξ ∈ Γ (D + D')) (m : ξ ∈ relations (ι := ι) (R := R) Γ b P D') :
    ev s • ξ ∈ relations Γ b P (D + D') := by
  refine (iSup_le fun l => ?_ : _ ≤ (relations Γ b P (D + D')).comap (DistribSMul.toLinearMap Λ V (ev s))) m
  rintro _ ⟨ξ, m, rfl⟩
  exact Submodule.mem_iSup_of_mem l ⟨_, add_sub_assoc D .. ▸ h m, by simp [← mul_smul, (commute_evenEmbedding_oddEmbedding ..).eq]⟩

end

variable {R ι Ω : Type} [OpField R] {𝒮 : ℝ × ℝ → AddSubgroup R} {D : ℝ × ℝ} {f : R}

variable (𝒮) in
structure IsAlgebra : Prop where
  one_mem : 1 ∈ 𝒮 0
  mul_mem {D D' : ℝ × ℝ} {f f' : R} : f ∈ 𝒮 D → f' ∈ 𝒮 D' → f * f' ∈ 𝒮 (D + D')
  swaps (g : 𝔖) (f : ℕ → R) : ∃ θ : Rˣ, θ.1 ∈ 𝒮 0 ∧ θ⁻¹.1 ∈ 𝒮 0 ∧ ∀ n, θ * f n = g • f n * θ
  units (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {S : Set Site} : S.Countable → ∃ E : Ω → Ω → R, Hall.IsUnits E ∧ ∀ p q, E p q ∈ 𝒮 0 ∧ Lies Sᶜ (E p q)

theorem HasImage.algebra {R₁ : Type} [Sections R₁] {B : Space₂ 𝒮} {Y : Space R₁} {x : R₁ →ₒ R} (h : HasImage B Y x) : IsAlgebra 𝒮 where
  one_mem := map_one x ▸ h.snd_mem (const_mem (one_mem _))
  mul_mem := h.mul_mem
  swaps g f := let ⟨θ, e⟩ := h.swaps g f
    ⟨θ.map (x.toRingHom.comp (consts R₁).subtype).toMonoidHom, h.snd_mem (const_mem θ.1.2), h.snd_mem (const_mem θ⁻¹.1.2), e⟩
  units Ω _ _ _ _ c := let ⟨_, u, k⟩ := exists_const_units R₁ Ω c; ⟨_, u.map x.toRingHom, fun p q => ⟨h.snd_mem (const_mem (k p q).1), x.lies_iff.2 (k p q).2⟩⟩

theorem IsAlgebra.move_mem (h : IsAlgebra 𝒮) (J) (m : f ∈ 𝒮 D) : move J f ∈ 𝒮 D := by
  obtain ⟨g, e⟩ := exists_move_eq J f
  obtain ⟨θ, a, b, k⟩ := h.swaps g fun _ => f
  simpa [e, k 0] using h.mul_mem (h.mul_mem a m) b

namespace Space₂
variable (B : Space₂ 𝒮) (h : IsAlgebra 𝒮) {γ γ' : R →+* R}

def even : Space₂ 𝒮 :=
  { B with
    left := .compHom _ ev
    comm := letI := B.left; @SMulCommClass.mk R B.Λ B.Amb ⟨fun s ξ => ev s • ξ⟩ _ fun s => B.comm.smul_comm (ev s)
    smul_mem := fun m => B.smul_mem (h.move_mem _ m) }

def odd (b : ι → ℝ × ℝ) (P : ι → R) : ℝ × ℝ → Submodule B.Λ B.Amb := relations B.Γ b P

theorem span_le {𝓢 : Set ((ℝ × ℝ) × (Ω → R))} (m : ∀ p ∈ 𝓢, ∀ ω, p.2 ω ∈ 𝒮 p.1) (D) : spanOf B.Γ 𝓢 D ≤ .pi univ fun _ => B.Γ D :=
  iSup₂_le fun p i => Submodule.map_le_iff_le_comap.2 fun _ k ω _ => by simpa using B.smul_mem (m p i ω) k

theorem pi_ne_top [Finite Ω] {X Z : Submodule B.Λ (Ω → B.Amb)} (l : X ≤ .pi univ fun _ => B.Γ D) : B.G X Z ≠ ∞ :=
  have := Fintype.ofFinite Ω
  ne_top_of_le_ne_top (by rw [B.G.pi]; exact ENNReal.sum_ne_top.2 fun _ _ => B.finite D) (B.G.mono l (Submodule.pi_univ_bot.trans_le bot_le))

variable {B}

theorem Keeps.comp (a : B.Keeps γ) (b : B.Keeps γ') : B.Keeps (γ.comp γ') := ⟨fun m => a.mem (b.mem m), fun T m => (a.len T fun k => b.mem (m k)).trans (b.len T m)⟩

theorem Keeps.iSup (k : B.Keeps γ) {f : ι → R} {D : ι → ℝ × ℝ} (T) (m : ∀ i, f i ∈ 𝒮 (D i)) :
    B.G (⨆ i, (B.Γ (T - D i)).map (DistribSMul.toLinearMap B.Λ B.Amb (γ (f i)))) ⊥ = B.G (⨆ i, (B.Γ (T - D i)).map (DistribSMul.toLinearMap B.Λ B.Amb (f i))) ⊥ := by
  rw [len_iSup, eq_comm, len_iSup]
  refine iSup_congr fun S => ?_
  have := k.len (f := fun i : S => f i.1) (D := fun i => D i.1) T fun i => m i.1
  exact this.symm

theorem Respects.keeps {φ : R ≃+* R} (r : B.Respects ⊥ φ) : B.Keeps φ.toRingHom := ⟨fun {D f} m => r.mem ⟨(D, f), m, rfl⟩, fun {κ _ f D} T m => by
  simpa only [ideal_bot, sup_bot_eq, ideal.eq_1 _ B.Γ, Gens.map, ← range_comp, iSup_range] using!
    r.len (𝔞 := range fun k => (D k, f k)) (𝔠 := ∅) T (range_subset_iff.2 m) (empty_subset _)⟩

include h

variable (B) in
theorem keeps_move (J) : B.Keeps (moveHom J) := ⟨h.move_mem J, fun {κ _ f D} T m => by
  obtain ⟨g, e⟩ := exists_move_on J (countable_range f)
  obtain ⟨z, sub⟩ := countable_iff_exists_subset_range.1 (countable_range f)
  obtain ⟨θ, a, b, k⟩ := h.swaps g z
  exact len_conj B.G θ (fun i => let ⟨n, h⟩ := sub ⟨i, rfl⟩; by rw [moveHom_apply, e _ ⟨i, rfl⟩, ← h, k]) fun _ _ k =>
    ⟨by simpa using B.smul_mem a k, by simpa using B.smul_mem b k⟩⟩

theorem Keeps.columns [Finite Ω] (k : B.Keeps γ) {f : ι → Ω → R} {D : ι → ℝ × ℝ} (T) (m : ∀ i ω, f i ω ∈ 𝒮 (D i)) :
    B.G (⨆ i, (B.Γ (T - D i)).map (column B.Λ B.Amb (γ <| f i ·))) ⊥ = B.G (⨆ i, (B.Γ (T - D i)).map (column B.Λ B.Amb (f i))) ⊥ := by
  classical
  obtain e | ⟨⟨o⟩⟩ := isEmpty_or_nonempty Ω
  · exact congrArg (B.G · ⊥) (Subsingleton.elim ..)
  have := Fintype.ofFinite Ω; have : Nonempty Ω := ⟨o⟩
  refine (len_iSup ..).trans ((iSup_congr fun S => ?_).trans (len_iSup ..).symm)
  obtain ⟨Z, c, l⟩ := exists_lies fun i : S => f i
  obtain ⟨E, u, e⟩ := h.units Ω c
  have comm (i : S) (ω p q) : Commute (f i ω) (E p q) := (((l.apply i).apply ω).apart (e p q).2 disjoint_compl_right).comm
  rw [len_pack _ u o comm fun _ p q _ i => by simpa using B.smul_mem (e p q).1 i,
    len_pack _ (u.map γ) o (fun i ω p q => (comm i ω p q).map γ) fun _ p q _ i => by simpa using B.smul_mem (k.mem (e p q).1) i,
    ← k.len (f := fun i : S => ∑ ω, E ω o * f i ω) T fun i => sum_mem fun ω _ => by simpa using h.mul_mem (e ω o).1 (m i ω)]
  simp only [map_sum, map_mul]

theorem Keeps.span [Finite Ω] (k : B.Keeps γ) {Gen Rel : Set ((ℝ × ℝ) × (Ω → R))} (D) (a : ∀ p ∈ Gen, ∀ ω, p.2 ω ∈ 𝒮 p.1) (b : ∀ p ∈ Rel, ∀ ω, p.2 ω ∈ 𝒮 p.1) :
    B.G (spanOf B.Γ (mapColumns γ Gen) D) (spanOf B.Γ (mapColumns γ Rel) D) = B.G (spanOf B.Γ Gen D) (spanOf B.Γ Rel D) := by
  have this {A : Set ((ℝ × ℝ) × (Ω → R))} (a : ∀ p ∈ A, ∀ ω, p.2 ω ∈ 𝒮 p.1) : B.G (spanOf B.Γ (mapColumns γ A) D) ⊥ = B.G (spanOf B.Γ A D) ⊥ := by
    rw [spanOf, mapColumns, iSup_image, spanOf, iSup_subtype', iSup_subtype']; exact k.columns h (D := fun p : A => p.1.1) D fun p => a p p.2
  have fin : B.G (spanOf B.Γ Rel D) ⊥ ≠ ∞ := B.pi_ne_top (B.span_le b D)
  rw [len_eq_sub _ fin, len_eq_sub _ (this b ▸ fin), this b, ← spanOf_union, ← spanOf_union, ← this (A := Rel ∪ Gen) fun p m => m.elim (b p) (a p)]
  simp only [mapColumns, image_union]

variable {b : ι → ℝ × ℝ} {P : ι → R} (mem : ∀ l, P l ∈ 𝒮 (b l))
include mem

theorem isSub_relations : (B.even h).IsSub (B.odd b P) :=
  have le (D) : B.odd b P D ≤ B.Γ D := iSup_le fun l => Submodule.map_le_iff_le_comap.2 fun _ k => add_sub_cancel (b l) D ▸ B.smul_mem (h.move_mem _ (mem l)) k
  have smul {D D' s} {ξ : B.Amb} (m : s ∈ 𝒮 D) : ξ ∈ B.odd b P D' → ev s • ξ ∈ B.odd b P (D + D') := relations_smul (B.smul_mem (h.move_mem _ m))
  ⟨le, smul⟩

end Space₂
end FormsAsCovers.Blur.Image
