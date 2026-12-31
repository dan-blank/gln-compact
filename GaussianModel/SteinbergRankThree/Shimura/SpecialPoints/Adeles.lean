import GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.UniquePrime

noncomputable section
namespace SteinbergRankThree.Special
open GaussianFoundations Module Function
open GaussianFoundations.Ideles (Place Idele Adele ev arch inorm atFin)

section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Place K}

theorem proj_eq_iff {s t : Adele K} : Away.proj v s = Away.proj v t ↔ arch s = arch t ∧ ∀ w ≠ v, ev w s = ev w t := by
  simp +contextual [Away.ext_iff, Away.ev_proj]

@[simp] theorem proj_atFin (u) : Away.proj v (atFin v u) = 1 :=
  (proj_eq_iff.2 ⟨by rw [arch_atFin, map_one], fun w n => by rw [ev_atFin_ne n, map_one]⟩).trans (map_one _)

theorem val_awayIdele (u : (Away v)ˣ) : (Away.idele u).1 = u.1.adele + adeleAt v 1 := rfl
@[simp] theorem proj_awayIdele (u : (Away v)ˣ) : Away.proj v (Away.idele u) = u := by simp [val_awayIdele]

end

variable [Datum] (x : Special)

theorem exists_coords (b : Basis (Fin 3) E x.F) :
    ∃ e : Away x.prime ≃ₜ (Fin 3 → Scal), ∀ a, e (algebraMap x.F _ a) = fun i => algebraMap E _ (b.repr a i) := by
  have k {s t} : (∀ i, Away.proj lam (adeleCoords b s i) = Away.proj lam (adeleCoords b t i)) ↔ Away.proj x.prime s = Away.proj x.prime t := by
    simp only [proj_eq_iff, forall_and, arch_adeleCoords_eq_iff]
    exact .and .rfl ⟨fun h w n => (ev_adeleCoords_eq_iff b).1 (h · _ (mt x.primeUnder_eq_iff.1 n)) w rfl,
      fun h i v n => (ev_adeleCoords_eq_iff b).2 (fun w e => h w (by rintro rfl; simp_all)) i⟩
  refine ⟨⟨⟨fun u i => Away.proj lam (adeleCoords b u.adele i), fun r => Away.proj _ ((adeleCoords b).symm fun i => (r i).adele),
    fun u => (k.1 (by simp)).trans u.proj_adele, fun r => funext fun i => (k.2 (Away.proj_adele _) i).trans (by simp)⟩,
    by dsimp; fun_prop, by dsimp; fun_prop⟩, fun a => funext fun i => (k (t := algebraMap x.F _ a) |>.2 (by simp) i).trans (by simp)⟩

theorem denseRange_algebraMap : DenseRange (algebraMap x.F (Away x.prime)) := by
  have d : DenseRange (algebraMap E Scal) := .of_comp (g := fun a => basisD.repr a 0) (by
    simpa [comp_def, Alg.coords_apply] using ((surjective_eval 0).comp (Alg.coords (R := Scal)).surjective).denseRange.comp denseRange_addr (by fun_prop))
  let b := finBasisOfFinrankEq E _ x.finrank
  obtain ⟨e, h⟩ := x.exists_coords b
  refine Dense.mono ?_ (e.symm.surjective.denseRange.comp (.piMap fun _ => d) e.symm.continuous)
  rintro _ ⟨r, rfl⟩
  obtain ⟨a, rfl⟩ := b.equivFun.surjective r
  exact ⟨a, e.eq_symm_apply.2 (h a)⟩

theorem extend_field (l : x.F →ₗ[E] D) : ∃ f : Away x.prime → Addr, Continuous f ∧ ∀ a, f (algebraMap x.F _ a) = addr (l a) := by
  let b := finBasisOfFinrankEq E _ x.finrank
  obtain ⟨e, h⟩ := x.exists_coords b
  exact ⟨fun u => ∑ i, e u i • addr (l (b i)), by fun_prop, fun a => by simp only [h, ← Alg.of_smul, ← l.map_smul, ← map_sum, b.sum_repr]⟩

theorem exists_away : ∃ f : Away x.prime →+* Addr, Continuous f ∧ ∀ a, f (algebraMap x.F _ a) = addr (x.incl a) := by
  obtain ⟨f, c, h⟩ := x.extend_field x.incl.toLinearMap
  refine ⟨⟨⟨⟨f, by simpa using h 1⟩, ?_⟩, by simpa using h 0, ?_⟩, c, h⟩ <;> dsimp <;>
    refine x.denseRange_algebraMap.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun a b => ?_
  exacts [by simpa [h] using h (a * b), by simpa [h] using h (a + b)]

def away : Away x.prime →+* Addr := x.exists_away.choose

@[fun_prop] theorem continuous_away : Continuous x.away := x.exists_away.choose_spec.1
@[simp] theorem away_algebraMap (a) : x.away (algebraMap x.F _ a) = addr (x.incl a) := x.exists_away.choose_spec.2 a

def idele : Idele x.F →* Addrˣ := Units.map (x.away.comp (Away.proj _)).toMonoidHom

@[simp] theorem val_idele (t) : (x.idele t).1 = x.away (Away.proj _ t.1) := rfl
@[fun_prop] theorem continuous_idele : Continuous x.idele := .units_map _ (x.continuous_away.comp Away.continuous_proj)
end SteinbergRankThree.Special
