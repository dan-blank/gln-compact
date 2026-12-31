import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FittingLemma

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule
open scoped ENNReal NNReal
variable {𝔻 𝔼 R R' Λ ι : Type} [AddCommGroup 𝔻] [AddCommGroup 𝔼] [Ring R] [Ring R'] [Ring Λ] {𝓡 : Graded 𝔻 R} {𝓢 : Graded 𝔼 R'} {ρ : SubquotientModule₂ 𝔻 R Λ → ℝ≥0∞}
  {N N' : SubquotientModule₂ 𝔻 R Λ} {G : Gauge Λ} {θ : 𝔻 → R} {a b c t : 𝔻}

def SubquotientModule₂.Covers (N N' : SubquotientModule₂ 𝔻 R Λ) (𝓡 : Graded 𝔻 R) (G : Gauge Λ) : Prop := ∃ f, N.IsHom N' 𝓡 f ∧ ∀ t, G (N'.top t) (N.range N' f t) = 0

theorem SubquotientModule₂.Covers.pull {p Φ} (m : 𝓢.Maps 𝓡 p Φ) : N.Covers N' 𝓡 G → (N.pull p Φ).Covers (N'.pull p Φ) 𝓢 G | ⟨_, h, z⟩ => ⟨_, h.pull m, fun _ => z _⟩

set_option maxHeartbeats 800000 in
theorem SubquotientModule₂.Covers.thick {R : Type} [Sections R] {𝓡 : Graded ℚ R} {N N' : SubquotientModule₂ ℚ R Λ} {Y 𝒢 m} (k : N.Thick 𝓡 G Y 𝒢 m) : N.Covers N' 𝓡 G → N'.Thick 𝓡 G Y 𝒢 m := by
  refine fun ⟨f, h, z⟩ => ⟨h.tgt, fun Ω _ Gen Rel t mem => le_trans ?_ (k.le t mem)⟩
  have sec {p} (i : p ∈ Gen ∪ Rel) (ω) := Graded.mem_sub (𝓡 := 𝓡) (p := (p.1, p.2 ω)) (mem p i ω) t
  let F := (f t).compLeft Ω
  let B : Submodule Λ (Ω → N'.V) := .pi .univ fun _ => N'.bot t
  have top {X} (l : X ⊆ Gen ∪ Rel) : N.span X t ≤ .pi .univ fun _ => N.top t := iSup₂_le fun p i => map_le_iff_le_comap.2 fun ξ x ω _ => k.top (sec (l i) ω) _ x
  have null : G (N'.span Gen t) ((N.span Gen t).map F ⊔ B) = 0 := G.iSup_eq_zero.2 fun p => G.iSup_eq_zero.2 fun i => by
    refine bot_unique ((G.anti_right ?_).trans ((G.map_le _ _ (N.range N' f _)).trans (z _).le))
    rw [SubquotientModule₂.range, Submodule.map_sup]
    refine sup_le ?_ (le_sup_of_le_right ?_)
    · rintro _ ⟨_, ⟨ξ, x, rfl⟩, rfl⟩
      refine mem_sup.2 ⟨F _, mem_map_of_mem (mem_iSup_of_mem p (mem_iSup_of_mem i (mem_map_of_mem x))), _, ?_, add_sub_cancel ..⟩
      exact fun ω _ => sub_mem_comm_iff.1 (h.comm (sec (.inl i) ω) x)
    rintro _ ⟨ξ, x, rfl⟩ ω _; exact h.tgt.bot (sec (.inl i) ω) _ x
  have rel : N.span Rel t ≤ (N'.span Rel t ⊔ B).comap F := iSup₂_le fun p i => by
    rintro _ ⟨ξ, x, rfl⟩
    obtain ⟨η, w, β, y, e⟩ := mem_sup.1 (h.top x)
    refine mem_comap.2 (mem_sup.2 ⟨_, mem_iSup_of_mem p (mem_iSup_of_mem i (mem_map_of_mem w)), _, ?_, add_sub_cancel ..⟩)
    intro ω _
    have := add_mem (h.comm (sec (.inr i) ω) x) (h.tgt.bot (sec (.inr i) ω) _ y)
    rwa [sub_add, ← map_sub, ← eq_sub_of_add_eq e] at this
  refine (G.triangle _ ((N.span Gen t).map F ⊔ B) _).trans ?_
  rw [null, zero_add, ← G.self_inf (N.span Gen t)]
  refine (G.sup_le_add ..).trans ?_
  rw [G.eq_zero (X := B) le_sup_right, add_zero, G.map_left]
  refine G.anti_right fun ξ ⟨x, w⟩ => ?_
  obtain ⟨u, i, v, j, rfl⟩ := mem_sup.1 w
  exact add_mem (rel i) (mem_sup_right fun ω o => h.bot (((N.top t).add_mem_iff_right (top Set.subset_union_right i ω o)).1 (top Set.subset_union_left x ω o)) (j ω o))

abbrev SubquotientModule₂.shift (N : SubquotientModule₂ 𝔻 R Λ) (a : 𝔻) : SubquotientModule₂ 𝔻 R Λ := N.along (· - a) id

structure IsPowers (θ : 𝔻 → R) : Prop where
  add (a b : 𝔻) : θ (a + b) = θ a * θ b
  comm (a : 𝔻) (s : R) : Commute (θ a) s

abbrev SubquotientModule₂.times (N : SubquotientModule₂ 𝔻 R Λ) (θ : 𝔻 → R) (a : 𝔻) : 𝔻 → Submodule Λ N.V := N.ideal {(a, θ a)} N.top

variable {k : ℕ} {J : Fin k → 𝔻 → Submodule Λ N.V}

end FormsAsCovers.Blur.ModuleRanks
