import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.SylvesterRanks

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule Filter Topology
open scoped ENNReal NNReal
variable {𝔻 𝔼 R R' Λ ι : Type} [AddCommGroup 𝔻] [AddCommGroup 𝔼] [Ring R] [Ring R'] [Ring Λ] {𝓡 𝓡' : Graded 𝔻 R} {𝓢 : Graded 𝔼 R'} {ρ : SubquotientModule₂ 𝔻 R Λ → ℝ≥0∞}
  {N N' : SubquotientModule₂ 𝔻 R Λ} {A B : 𝔻 → Submodule Λ N.V} {G : Gauge Λ} {f : 𝔻 → N.V →ₗ[Λ] N'.V} {𝓓 : Finset 𝔻}

theorem SubquotientModule₂.IsHom.len_eq (h : N.IsHom N' 𝓡 f) (o : N.Onto N' f) (t) : N'.len G t = G (N.part t) ((N'.bot t).comap (f t)) := by
  have m := 𝓡.one_mem' t
  rw [← G.map_left, SubquotientModule₂.len, ← G.sup_self, ← G.sup_self (map _ (N.part t))]
  refine congrArg (G · _) (le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right))
  · exact fun η y => h.tgt.eq_of_part y ▸ h.act_mem m (o t y)
  rintro _ ⟨_, ⟨ξ, x, rfl⟩, rfl⟩
  obtain ⟨u, y, β, z, e⟩ := mem_sup.1 (h.top x)
  exact mem_sup.2 ⟨_, ⟨u, y, rfl⟩, _, add_mem (h.comm m x) (h.tgt.bot m _ z), by rw [← e, map_add]; abel⟩

theorem isRank_len (t : 𝔻) : IsRank 𝓡 fun N : SubquotientModule₂ 𝔻 R Λ => N.len G t where
  onto h o := by rw [h.len_eq o, SubquotientModule₂.len, ← G.self_inf _ (SubquotientModule₂.bot _ t)]; exact G.anti_right fun _ x => h.bot (h.src.part_le x.1) x.2
  iso h o i := by rw [h.len_eq o, ← G.self_inf]; exact G.anti_right fun _ x => i _ _ x.1 x.2
  ext h a l := (h.len_add a l t).ge
  sum _ _ := SubquotientModule₂.len_prod.ge

structure IsFirm (𝓡 : Graded 𝔻 R) (G : Gauge Λ) (ρ : SubquotientModule₂ 𝔻 R Λ → ℝ≥0∞) : Prop extends IsRank 𝓡 ρ where
  null {N : SubquotientModule₂ 𝔻 R Λ} {A B : 𝔻 → Submodule Λ N.V} : N.Over 𝓡 → (N.mod A B).Over 𝓡 → A ≤ N.top → B ≤ N.bot → (∀ t, G (N.top t) (A t ⊔ B t) = 0) →
    (∀ t, G (N.bot t) (B t) = 0) → ρ (N.mod A B) ≤ ρ N

namespace IsFirm
variable (r : IsFirm 𝓡 G ρ)
include r

theorem mono (l : 𝓡 ≤ 𝓡') : IsFirm 𝓡' G ρ := ⟨r.1.mono l, fun h k => r.null (h.mono l) (k.mono l)⟩

theorem const_mul (c : ℝ≥0∞) : IsFirm 𝓡 G (c * ρ ·) := ⟨r.1.const_mul c, fun h k a b x y => by grw [r.null h k a b x y]⟩

theorem pull {p Φ} (m : 𝓡.Maps 𝓢 p Φ) : IsFirm 𝓢 G fun N : SubquotientModule₂ 𝔼 R' Λ => ρ (N.pull p Φ) :=
  ⟨r.1.pull m, fun h k a b x y => r.null (h.pull m) (k.pull m) (fun _ => a _) (fun _ => b _) (fun _ => x _) fun _ => y _⟩

theorem cut {𝔞} (i : 𝓡.IsIdeal 𝔞) : IsFirm 𝓡 G fun N => ρ (N.cut 𝔞) := by
  refine ⟨r.1.cut i, fun {N A B} h k a b x y => r.null (N := N.cut 𝔞) (h.cut i) (k.cut i) a (sup_le_sup b fun _ => SubquotientModule₂.ideal_mono (N := N) le_rfl a)
    (fun t => bot_unique ((G.anti_right (sup_le_sup_left le_sup_left _)).trans (x t).le)) fun t => bot_unique ((G.sup_le_add ..).trans (add_nonpos
      ((G.anti_right le_sup_left).trans (y t).le) (G.iSup_eq_zero.2 fun p => G.iSup_eq_zero.2 fun m => bot_unique ?_).le))⟩
  refine (G.anti_right ?_).trans ((G.map_le ..).trans (x _).le)
  exact map_le_iff_le_comap.2 (_root_.sup_le (fun _ z => mem_sup_right (SubquotientModule₂.mem_ideal (N := N) m rfl z)) fun _ z => mem_sup_left (k.bot (Graded.mem_sub (i.subset m) t) _ z))

end IsFirm

abbrev SubquotientModule₂.quots (N : SubquotientModule₂ 𝔻 R Λ) (J : ι → 𝔻 → Submodule Λ N.V) : SubquotientModule₂ 𝔻 R Λ :=
  ⟨ι → N.V, fun a b s => (N.act a b s).compLeft ι, fun t => .pi .univ fun _ => N.top t, fun t => .pi .univ fun i => N.bot t ⊔ J i t⟩

variable {J : ι → 𝔻 → Submodule Λ N.V}

theorem SubquotientModule₂.Over.quots (h : N.Over 𝓡) (j : ∀ i, N.Stable 𝓡 (J i)) : (N.quots J).Over 𝓡 :=
  ⟨⟨fun x y => by simp only [h.add x y]; rfl, fun x y => by simp only [h.mul x y]; rfl⟩, fun _ _ _ m _ x i z => h.top m _ (x i z),
    fun _ _ _ m _ x i z => h.bot.sup (j i) m _ (x i z)⟩

theorem IsRank.prod (r : IsRank 𝓡 ρ) (h : N.Over 𝓡) (k : N'.Over 𝓡) : ρ (N.prod N') = ρ N + ρ N' := by
  have a : (N.prod N').Stable 𝓡 fun t => (N.top t).prod ⊥ := (h.prod (k.sub SubquotientModule₂.stable_bot)).top
  refine le_antisymm ((r.ext (h.prod k) a fun _ => prod_mono le_rfl bot_le).trans (add_le_add ?_ ?_)) (r.sum h k)
  · exact r.onto (f := fun _ => .inl Λ N.V N'.V) ⟨h, (h.prod k).sub a, fun x => mem_sup_left ⟨x, rfl⟩, fun _ y => ⟨y, zero_mem _⟩, by simp⟩
      fun t => ((h.prod k).sub a).part_le.trans (le_sup_of_le_left (map_inl _).ge)
  refine r.onto (f := fun _ => .inr Λ N.V N'.V) ⟨k, (h.prod k).quot a, fun x => mem_sup_left ⟨zero_mem _, x⟩, fun _ y => mem_sup_left ⟨zero_mem _, y⟩, by simp⟩ fun t ξ x => ?_
  replace x := (h.prod k).part_le x
  exact mem_sup.2 ⟨_, ⟨ξ.2, x.2, rfl⟩, (ξ.1, 0), mem_sup_right ⟨x.1, rfl⟩, by simp⟩

theorem IsRank.quots (r : IsRank 𝓡 ρ) (h : N.Over 𝓡) {k} (z : k ≠ 0) {J : Fin k → 𝔻 → Submodule Λ N.V} (j : ∀ i, N.Stable 𝓡 (J i)) :
    ρ (N.quots J) = ∑ i, ρ (N.quot (J i)) := by
  have iso {N N' : SubquotientModule₂ 𝔻 R Λ} (f) (h : N.IsHom N' 𝓡 f) (o i) := (r.iso h o i).antisymm (r.onto h o)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
  clear z
  induction k with
  | zero =>
    rw [Fin.sum_univ_one]
    exact iso (N := N.quots J) (fun _ => .proj 0) ⟨h.quots j, h.quot (j 0), fun x => mem_sup_left (x 0 trivial), fun _ y => y 0 trivial, by simp⟩
      (fun t ξ x => mem_sup_left ⟨fun _ => ξ, fun _ _ => h.part_le x, rfl⟩) fun _ _ _ y => Fin.forall_fin_one.2 fun _ => y
  | succ k e =>
    rw [Fin.sum_univ_succ, ← e fun _ => j _, ← r.prod (h.quot (j 0)) (h.quots fun _ => j _)]
    exact iso (N := N.quots J) (fun _ => (LinearMap.proj 0).prod (.funLeft Λ N.V Fin.succ)) ⟨h.quots j, (h.quot (j 0)).prod (h.quots fun _ => j _),
      fun x => mem_sup_left ⟨x 0 trivial, fun _ => x _⟩, fun _ y => ⟨y 0 trivial, fun _ => y _⟩, fun _ _ => Set.mem_of_eq_of_mem (sub_self _) (Submodule.zero_mem _)⟩
      (fun t ξ x => have x := ((h.quot (j 0)).prod (h.quots fun i : Fin (k + 1) => j i.succ)).part_le x
        mem_sup_left ⟨Fin.cons ξ.1 ξ.2, Fin.forall_fin_succ.2 ⟨fun _ => x.1, x.2⟩, rfl⟩) fun _ _ _ y => Fin.forall_fin_succ.2 ⟨fun _ => y.1, y.2⟩

end FormsAsCovers.Blur.ModuleRanks
