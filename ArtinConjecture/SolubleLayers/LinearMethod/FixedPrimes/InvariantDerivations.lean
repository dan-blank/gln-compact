import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
namespace ArtinSoluble.L
open TrivSqZeroExt
variable {A : Type} [CommRing A]

def Der.re : DualNumber A →+* A := (fstHom A A A).toRingHom
@[simp] theorem Der.re_apply (x : DualNumber A) : re x = x.fst := rfl

theorem Der.char {G Λ : Type} [Group G] [CommRing Λ] (u : G →* A) (a : G →* Multiplicative Λ) (i : Λ →+* A) :
    ∃ χ : G →* (DualNumber A)ˣ, ∀ g, (χ g).1.fst = u g ∧ (χ g).1.snd = i (a g).toAdd * u g :=
  ⟨MonoidHom.toHomUnits ⟨⟨fun g => inl (u g) + inr (i (a g).toAdd * u g), by simp⟩, fun g h => TrivSqZeroExt.ext (by simp) (by simp; ring)⟩, by simp⟩

theorem Der.map {B : Type} [CommRing B] (j : B →+* A) : ∃ k : DualNumber B →+* DualNumber A, ∀ x, (k x).fst = j x.fst ∧ (k x).snd = j x.snd :=
  ⟨.mk' ⟨⟨fun x => inl (j x.fst) + inr (j x.snd), by simp⟩, fun _ _ => by ext <;> simp⟩ fun _ _ => by ext <;> simp, fun _ => ⟨add_zero _, zero_add _⟩⟩

def Der.ideal (J : Ideal A) : Ideal (DualNumber A) := J.map (algebraMap A _) ⊔ .span {DualNumber.eps}

theorem Der.mem {J : Ideal A} {x : DualNumber A} (h : x.fst ∈ J) : x ∈ ideal J := by
  rw [show x = algebraMap A _ x.fst + inl x.snd * DualNumber.eps by ext <;> simp [algebraMap_eq_inl]]
  exact Submodule.add_mem_sup (Ideal.mem_map_of_mem _ h) (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩)

theorem Der.complete {J : Ideal A} [c : IsAdicComplete J A] (h : J.FG) : IsAdicComplete (ideal J) (DualNumber A) := by
  have e (I : Ideal A) (x y : A × A) : x ≡ y [SMOD (I • ⊤ : Submodule A _)] ↔
      x.1 ≡ y.1 [SMOD (I • ⊤ : Submodule A _)] ∧ x.2 ≡ y.2 [SMOD (I • ⊤ : Submodule A _)] := by
    simp only [SModEq.sub_mem]
    refine ⟨fun h => ⟨Submodule.smul_top_le_comap_smul_top I (.fst A A A) h, Submodule.smul_top_le_comap_smul_top I (.snd A A A) h⟩, fun h => ?_⟩
    rw [← Prod.fst_add_snd (x - y)]
    exact add_mem (Submodule.smul_top_le_comap_smul_top I (.inl A A A) h.1) (Submodule.smul_top_le_comap_smul_top I (.inr A A A) h.2)
  have : IsAdicComplete J (A × A) :=
    { haus' := fun x h => Prod.ext (c.haus' _ fun n => ((e ..).1 (h n)).1) (c.haus' _ fun n => ((e ..).1 (h n)).2)
      prec' := fun f h => by
        obtain ⟨a, ha⟩ := c.prec' (fun n => (f n).1) fun l => ((e ..).1 (h l)).1
        obtain ⟨b, hb⟩ := c.prec' (fun n => (f n).2) fun l => ((e ..).1 (h l)).2
        exact ⟨(a, b), fun n => (e ..).2 ⟨ha n, hb n⟩⟩ }
  have : IsAdicComplete (J.map (algebraMap A (DualNumber A))) (DualNumber A) := 
    (fun (B : Type) [CommRing B] [Algebra A B] (h : IsAdicComplete J B) => (IsAdicComplete.map_algebraMap_iff (S := B) J B).2 h) (DualNumber A) this
  exact ArtinSoluble.Iwasawa.Adic.isAdicComplete_of_le_radical (sup_le Ideal.le_radical ((Ideal.span_singleton_le_iff_mem _).2 ⟨2, by simp⟩))
    (Submodule.FG.sup (h.map _) (Submodule.fg_span_singleton _))

variable {p : ℕ} [Fact p.Prime] {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [PComplete p Λ] [IsNoetherianRing Λ]
open Iwasawa

end ArtinSoluble.L
