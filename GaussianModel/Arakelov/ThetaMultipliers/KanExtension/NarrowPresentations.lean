import GaussianModel.Arakelov.ThetaMultipliers.KanExtension.ToricExtension

noncomputable section
namespace Arakelov.Theta
open Finset Filter Topology

variable {G A C Λ σ ι : Type} [AddCommGroup G] [Ring A] [CommRing C] [Ring Λ] {𝒜 : Graded G A} {𝒞 : Graded G C} [Fintype σ]

def Generates (𝒜 : Graded G A) (y : σ → A) (u e : G) : Prop := ∀ f ∈ 𝒜.deg e, ∃ g : σ → A, (∀ j, g j ∈ 𝒜.deg (e - u)) ∧ ∑ j, g j * y j = f

namespace Into
variable (φ : 𝒞 →ᵍ 𝒜)

structure Presents (y : σ → C) (u e : G) : Prop where
  mem (j) : y j ∈ 𝒞.deg u
  generates : Generates 𝒜 (φ <| y ·) u e
  relations {g : σ → A} : (∀ j, g j ∈ 𝒜.deg (e - u)) → ∑ j, g j * φ (y j) = 0 →
    g ∈ AddSubgroup.closure {g | ∃ d, ∃ f ∈ 𝒜.deg d, ∃ s : σ → C, (∀ j, s j ∈ 𝒞.deg (e - u - d)) ∧ ∑ j, s j * y j = 0 ∧ (fun j => f * φ (s j)) = g}

def Reduces (D : Set G) (e u : G) : Prop := ∃ (σ : Type) (_ : Fintype σ) (y : σ → C), φ.Presents y u e ∧
  ∀ d ∈ D, Generates 𝒞 y u (e - d) ∨ d - u ∈ D ∧ Generates 𝒜 (φ <| y ·) u d

inductive Reaches (D : Set G) : G → Prop
  | mem {e} : e ∈ D → Reaches D e
  | empty {e} : 𝒜.deg e = ⊥ → (∀ d ∈ D, 𝒞.deg (e - d) = ⊥) → Reaches D e
  | step {e u} : φ.Reduces D e u → Reaches D (e - u) → Reaches D e

variable {φ} {D : Set G} {a e u : G}

theorem Reaches.generate (h : φ.Reaches D e) : 𝒜.deg e ≤ .closure {g | ∃ d ∈ D, ∃ f ∈ 𝒜.deg d, ∃ t ∈ 𝒞.deg (e - d), f * φ t = g} := by
  induction h with
  | mem h => exact fun f m => AddSubgroup.subset_closure ⟨_, h, f, m, 1, Graded.cast 𝒞.one_mem, by simp⟩
  | empty h => simp [h]
  | step h _ ih =>
    obtain ⟨σ, _, y, p, -⟩ := h
    intro f m
    obtain ⟨g, k, rfl⟩ := p.generates f m
    refine sum_mem fun j _ => (AddSubgroup.mem_comap (f := .mulRight (φ (y j)))).1 ((AddSubgroup.closure_le _).2 ?_ (ih (k j)))
    rintro _ ⟨d, h, f, m, t, k, rfl⟩
    exact AddSubgroup.subset_closure ⟨d, h, f, m, _, Graded.mul_mem k (p.mem j), by simp [mul_assoc]⟩

theorem IsLinear.extend {V : 𝒞.Mod Λ} {F} (h : φ.IsLinear V a D F) (reach : ∀ e, φ.Reaches D e) :
    ∃ F', φ.IsLinear V a .univ F' ∧ ∀ b, b - a ∈ D → ∀ f ∈ 𝒜.deg (b - a), F' b f = F b f := by
  let Γ (c) : AddSubgroup (A × V c) := .closure {p | ∃ b, b - a ∈ D ∧ ∃ f ∈ 𝒜.deg (b - a), ∃ t ∈ 𝒞.deg (c - b), (f * φ t, V.act b c t (F b f)) = p}
  let act (b c t) : A × V b →+ A × V c := .prodMap (.mulRight (φ t)) (V.act b c t).toAddMonoidHom
  have gen {b c f t} (p : b - a ∈ D) (q : f ∈ 𝒜.deg (b - a)) (m : t ∈ 𝒞.deg (c - b)) : act b c t (f, F b f) ∈ Γ c := AddSubgroup.subset_closure ⟨b, p, f, q, t, m, rfl⟩
  have comp {b c d s t} (p : s ∈ 𝒞.deg (c - b)) (q : t ∈ 𝒞.deg (d - c)) (x) : act c d t (act b c s x) = act b d (s * t) x := Prod.ext (by simp [act, mul_assoc]) (V.act_act p q _)
  have mul {b c t} (m : t ∈ 𝒞.deg (c - b)) : Γ b ≤ (Γ c).comap (act b c t) := (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨d, p, f, q, s, k, rfl⟩; exact Set.mem_of_eq_of_mem (s := Γ c) (comp k m (f, F d f)) (gen p q (Graded.mul_mem k m))
  have total (b) : 𝒜.deg (b - a) ≤ (Γ b).map (.fst ..) := (reach _).generate.trans <| (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨d, p, f, q, t, m, rfl⟩; exact ⟨_, gen (b := a + d) (by simpa) (Graded.cast q) (Graded.cast m), rfl⟩
  have single (e) (r : φ.Reaches D e) : ∀ b, b - a = e → ∀ x ∈ Γ b, x.1 = 0 → x.2 = 0 := by
    induction r with
    | mem l =>
      rintro b rfl x m z
      let L : 𝒜.deg (b - a) →+ V b := .mk' (F b ·) fun f g => h.add l f.2 g.2
      obtain ⟨f, rfl⟩ := (AddSubgroup.closure_le ((𝒜.deg _).subtype.prod L).range).2 (by
        rintro _ ⟨d, p, f, q, s, k, rfl⟩; exact ⟨⟨_, Graded.mul_mem q (φ.mem k)⟩, congrArg (Prod.mk _) (h.mul p l q k)⟩) m
      exact (congrArg L (Subtype.ext z : f = 0)).trans L.map_zero
    | empty _ l =>
      rintro b rfl x m -
      exact congrArg Prod.snd (AddSubgroup.mem_bot.1 ((AddSubgroup.closure_le ⊥).2 (by
        rintro _ ⟨d, p, f, -, s, k, rfl⟩; simp [AddSubgroup.mem_bot.1 ((l _ p).le (Graded.cast k))]) m))
    | @step _ u r _ ih =>
      obtain ⟨σ, _, y, p, split⟩ := r
      rintro b rfl x m z
      have my (j) : y j ∈ 𝒞.deg (b - (b - u)) := Graded.cast (p.mem j)
      let L : (σ → A × V (b - u)) →+ A × V b := .mk' (fun v => ∑ j, act _ b (y j) (v j)) (by simp [sum_add_distrib])
      have key {d} {s : σ → C} (k : ∀ j, s j ∈ 𝒞.deg (b - u - d)) (x) : L (fun j => act d _ (s j) x) = act d b (∑ j, s j * y j) x :=
        (sum_congr rfl fun j _ => comp (k j) (my j) x).trans (Prod.ext (by simp [act, Prod.fst_sum, mul_sum])
          (Prod.snd_sum.trans (V.act_sum (fun j _ => Graded.mul_mem (k j) (my j)) _).symm))
      obtain ⟨v, k, rfl⟩ := (AddSubgroup.closure_le ((AddSubgroup.pi .univ fun _ => Γ (b - u)).map L)).2 (by
        rintro _ ⟨d, l, f, q, t, k, rfl⟩
        obtain o | ⟨l', o⟩ := split _ l
        · obtain ⟨s, m, rfl⟩ := o t (Graded.cast k)
          exact ⟨_, fun j _ => gen l q (Graded.cast (m j)), key (Graded.cast <| m ·) (f, F d f)⟩
        obtain ⟨g, m, rfl⟩ := o f q
        rw [sub_right_comm] at l' m
        have n (j) : y j ∈ 𝒞.deg (d - (d - u)) := Graded.cast (p.mem j)
        have := map_sum (AddMonoidHom.mk' (fun f : 𝒜.deg (d - a) => act d b t (f, F d f)) fun f g => by simp [← map_add, h.add l f.2 g.2])
          (fun j => ⟨_, Graded.mul_mem (m j) (φ.mem (n j))⟩) univ
        simp only [AddMonoidHom.mk'_apply, AddSubgroup.val_finsetSum] at this
        refine ⟨_, fun j _ => gen l' (m j) (Graded.cast k), .trans (sum_congr rfl fun j _ => ?_) this.symm⟩
        rw [comp (Graded.cast k) (my j), mul_comm, ← comp (n j) k, h.mul l' l (m j) (n j)]; rfl) m
      have deg (j) : (v j).1 ∈ 𝒜.deg (b - a - u) := (AddSubgroup.closure_le ((𝒜.deg (b - a - u)).comap (.fst A (V (b - u))))).2 (by
        rintro _ ⟨d, -, f, q, t, k, rfl⟩; exact Graded.mul_mem q (φ.mem k)) (k j trivial)
      obtain ⟨w, ⟨o, (e : L w = 0)⟩, same⟩ := (AddSubgroup.closure_le (((AddSubgroup.pi .univ fun _ => Γ (b - u)) ⊓ L.ker).map ((AddMonoidHom.fst ..).compLeft σ))).2 (by
        rintro _ ⟨d, f, q, s, m, z, rfl⟩
        obtain ⟨x, k, rfl⟩ := total (a + d) (Graded.cast q)
        exact ⟨_, ⟨fun j _ => mul (Graded.cast (m j)) k, (key (Graded.cast <| m ·) x).trans (by simp [z, act, Prod.ext_iff])⟩, rfl⟩) (p.relations deg (Prod.fst_sum.symm.trans z))
      rw [← show w = v from funext fun j => Prod.ext (congrFun same j) (sub_eq_zero.1 (ih _ (sub_right_comm ..) _ (sub_mem (o j trivial) (k j trivial))
        (sub_eq_zero.2 (congrFun same j)))), e]; rfl
  have this (b f) : ∃ v, f ∈ 𝒜.deg (b - a) → (f, v) ∈ Γ b := by
    by_cases m : f ∈ 𝒜.deg (b - a)
    exacts [have ⟨x, k, e⟩ := total b m; ⟨x.2, fun _ => e ▸ k⟩, ⟨0, (absurd · m)⟩]
  choose F' k using this
  have eq {b f v} (m : f ∈ 𝒜.deg (b - a)) (l : (f, v) ∈ Γ b) : F' b f = v := sub_eq_zero.1 (single _ (reach _) b rfl _ (sub_mem (k b f m) l) (sub_self _))
  exact ⟨F', ⟨fun _ p q => eq (add_mem p q) (add_mem (k _ _ p) (k _ _ q)), fun _ _ p q => eq (Graded.mul_mem p (φ.mem q)) (mul q (k _ _ p))⟩,
    fun b l f m => eq m (by simpa [act] using gen (c := b) l m (Graded.cast 𝒞.one_mem))⟩

variable (p : ι → G →+ ℝ)

end Into

open RamanujanBound.Koszul (sign)
open GaussianVarieties.Jets (kos kos_apply kos_kos)
variable [LinearOrder σ] {u e : G} {d : Finset σ → G}

end Arakelov.Theta
