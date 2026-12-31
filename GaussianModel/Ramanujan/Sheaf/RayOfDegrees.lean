import GaussianModel.Ramanujan.Sheaf.Regular
import GaussianModel.Ramanujan.Variety.Koszul.LeftResolution
import GaussianModel.Ramanujan.Variety.Points.LargeDegrees

namespace RamanujanBound
open CategoryTheory Limits Function Variety Filter

variable {k : Type} [CommRing k] {X : Variety k} [X.Projective] {g h : X.G} {M N : X.Mod} {Z : Set X.Point}

namespace Variety

theorem Polarises.large_H_eq_bot (hh : X.Polarises h) (g : X.G) :
    ∀ᶠ a in X.large, ∀ M : X.Mod, M.Regular h g → ∀ i, (M.H (i + 1)).deg a = ⊥ := by
  obtain ⟨n, top⟩ := X.exists_H_eq_zero
  obtain ⟨l, e, res⟩ := Mod.exists_resolved hh g n
  replace e : (l.map fun j => g + j • h).length = n := by simpa
  generalize (l.map fun j => g + j • h) = l at e res
  have O : X.O.IsRegular := eventually_large.2 fun _ hh => hh.eventually_good _
  filter_upwards [l.finite_toSet.eventually_all.2 fun b _ => (tendsto_add_large (-b)).eventually O] with a good M r i
  replace r := res M r
  replace e : n ≤ i + 1 + l.length := by omega
  clear res
  induction l generalizing M i with
  | nil => exact (Submodule.eq_bot_iff _).2 fun c _ => top M _ e c
  | cons b l ih =>
    obtain ⟨ι, f, null, r⟩ := r
    refine ShortExact.bot₃ (f := Mod.incl _ f.hom.ker) (g := f) (.ker null) (Mod.H_free_eq_bot.2 fun _ => (good b (by simp)).higher i) ?_
    exact ih (fun b m => good b (.tail _ m)) _ _ r (by simp at e; omega)

end Variety

namespace GrMod
variable {C : Type} [SmallCategory C] [Abelian C] {E F : X.Sheaf C}

theorem good_of_saturated (s : X.SaturatedOn .univ M) (z : ∀ i, (M.H (i + 1)).deg g = ⊥) : M.Good g :=
  have b := Mod.saturated_iff.1 s
  .of (fun _ _ t => (map_eq_zero_iff _ b.1).1 (toH_eq_zero.2 t)) (fun c _ => b.2 c) z

theorem isRegular_of_ray (s : X.SaturatedOn .univ E.el) (hh : X.Polarises h) (r : E.el.Regular h g) : E.IsRegular :=
  ⟨(hh.large_H_eq_bot g).mono fun _ z => good_of_saturated s (z _ r)⟩

omit [X.Projective] in
theorem H_eq_bot_iff_of_isoOn {u : M ⟶ N} (i : X.IsoOn .univ u.hom) (n : ℕ) : (M.H n).deg g = ⊥ ↔ (N.H n).deg g = ⊥ := by
  simp only [← Submodule.subsingleton_iff_eq_bot]
  exact (Mod.partEquiv (Mod.isoOfBijective (Mod.mapH u n) (Mod.mapH_bijective i n)) g).subsingleton_congr

theorem exists_of_ray (ρ : FreydMitchellRing C → (M ⟶ M)) (hh : X.Polarises h) (r : M.Regular h g)
    (d : ∀ᶠ n : ℕ in atTop, Definable (fun r => ρ r) (M.deg (g + n • h) : Set M)) :
    ∃ (E : X.Sheaf C) (u : M ⟶ E.el), E.IsRegular ∧ X.SaturatedOn .univ E.el ∧ E.el.Regular h g ∧ X.IsoOn .univ u.hom ∧
      ∀ r m, u (ρ r m) = E.op (FreydMitchellEmbedding C) r (u m) := by
  have sat : X.SaturatedOn .univ (M.H 0) := saturated_H _
  have c r m : M.toH (ρ r m) = Mod.mapH (ρ r) 0 (M.toH m) := (mapH_toH ..).symm
  obtain ⟨E, e, b, eq⟩ := exists_sheaf (M.H 0) (fun r => (Mod.mapH (ρ r) 0).hom) <| definable_of_ray sat _ hh.ample <|
    d.mono fun n d => (r n).bijOn.image_eq ▸ d.image M.toH.hom.toAddMonoidHom (r n).bijOn.injOn c
  obtain ⟨u, hu⟩ := Mod.exists_lift M.toH b.1 fun _ => b.2 _
  have i : X.IsoOn .univ u.hom := .of_comp_left (g := e.hom) (by rw [← Mod.hom_comp, hu]; exact M.isoOn_univ_toH_hom) (.of_injective b.1)
  replace hu m : e (u m) = M.toH m := congr($hu m)
  have s := sat.of_equiv (.ofBijective e.hom b)
  have r' : E.el.Regular h g := fun n => good_of_saturated s fun j => (H_eq_bot_iff_of_isoOn i _).1 ((r n).higher j)
  exact ⟨E, u, isRegular_of_ray s hh r', s, r', i, fun r m => b.1 (by rw [hu, eq, hu, c])⟩

theorem exists_hom_of_isoOn {q : M ⟶ E.el} (i : X.IsoOn Z q.hom) (s : X.SaturatedOn Z F.el) (u : M ⟶ F.el)
    (c : ∀ r m, ∃ n, q n = E.op (FreydMitchellEmbedding C) r (q m) ∧ u n = F.op (FreydMitchellEmbedding C) r (u m)) : ∃ f : E ⟶ F, ∀ m, f.el (q m) = u m := by
  obtain ⟨v, e⟩ := s.exists_hom i u
  refine ⟨ofElementMap v fun r => LinearMap.congr_fun (s.hom_ext (u := v.hom ∘ₗ (E.op _ r).hom) (v := (F.op _ r).hom ∘ₗ v.hom) i.surj fun m => ?_), by simpa⟩
  obtain ⟨n, a, b⟩ := c r m
  simp [← a, e, b]

end GrMod
end RamanujanBound
