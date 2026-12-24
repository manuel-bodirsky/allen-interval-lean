module

public import Allen.Geometry
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Allen.Incidence

/-- An interval, regarded as an edge of the complete graph on the rationals. -/
def Incident (e : I) (p : ℚ) := p = e.val.1 ∨ p = e.val.2

def Touch (e f : I) := ∃ p, Incident e p ∧ Incident f p

/-- Three pairwise intersecting edges with no common endpoint. -/
def Triangle (e f g : I) := Touch e f ∧ Touch f g ∧ Touch e g ∧
  ¬∃ p, Incident e p ∧ Incident f p ∧ Incident g p

private theorem incident_ext {e f : I} (h : ∀ p, Incident e p ↔ Incident f p) : e = f := by
  obtain ⟨⟨a,b⟩,hab⟩ := e
  obtain ⟨⟨c,d⟩,hcd⟩ := f
  change a < b at hab
  change c < d at hcd
  change ∀ x, (x = a ∨ x = b) ↔ x = c ∨ x = d at h
  have ha := (h a).mp (Or.inl rfl)
  have hb := (h b).mp (Or.inr rfl)
  apply Subtype.ext
  apply Prod.ext <;> dsimp <;> rcases ha with ha | ha <;> rcases hb with hb | hb <;> linarith

private theorem otherEnd {e : I} {p : ℚ} (hp : Incident e p) :
    ∃ q, q ≠ p ∧ ∀ x, Incident e x ↔ x = p ∨ x = q := by
  rcases hp with rfl | rfl
  · exact ⟨e.val.2,ne_of_gt e.property,fun _ => Iff.rfl⟩
  · exact ⟨e.val.1,ne_of_lt e.property,fun _ => or_comm⟩

private theorem edgeExists (p q : ℚ) (ne : p ≠ q) :
    ∃ e : I, ∀ x, Incident e x ↔ x = p ∨ x = q := by
  rcases lt_or_gt_of_ne ne with ht | ht
  · exact ⟨⟨(p,q),ht⟩,fun _ => Iff.rfl⟩
  · exact ⟨⟨(q,p),ht⟩,fun _ => or_comm⟩

private theorem uniqueCommon {e f : I} (ne : e ≠ f) {p q : ℚ}
    (ep : Incident e p) (fp : Incident f p) (eq : Incident e q) (fq : Incident f q) : p = q := by
  by_contra hn
  obtain ⟨a,_,ha⟩ := otherEnd ep
  obtain ⟨b,_,hb⟩ := otherEnd fp
  have qa := (ha q).mp eq |>.resolve_left (Ne.symm hn)
  have qb := (hb q).mp fq |>.resolve_left (Ne.symm hn)
  exact ne (incident_ext (fun x => (ha x).trans ((qa.symm.trans qb) ▸ (hb x).symm)))

theorem touch_iff_triangle {e f : I} (ne : e ≠ f) : Touch e f ↔ ∃ g, Triangle e f g := by
  constructor
  · rintro ⟨p,ep,fp⟩
    obtain ⟨q,qp,hq⟩ := otherEnd ep
    obtain ⟨r,rp,hr⟩ := otherEnd fp
    have qr : q ≠ r := fun eq => ne (incident_ext (fun x => (hq x).trans (eq ▸ (hr x).symm)))
    obtain ⟨g,hg⟩ := edgeExists q r qr
    refine ⟨g,⟨p,ep,fp⟩,⟨r,(hr r).mpr (.inr rfl),(hg r).mpr (.inr rfl)⟩,
      ⟨q,(hq q).mpr (.inr rfl),(hg q).mpr (.inl rfl)⟩,?_⟩
    rintro ⟨a,ea,fa,ga⟩
    have eq := uniqueCommon ne ep fp ea fa
    exact ((hg p).mp (eq ▸ ga)).elim qp.symm rp.symm
  · rintro ⟨_,h⟩
    exact h.1

/-- The star of the common point of two distinct incident edges is determined
by the triangle relation on edges. -/
private theorem star {e f : I} (ne : e ≠ f) {p : ℚ}
    (ep : Incident e p) (fp : Incident f p) (g : I) :
    Incident g p ↔ Touch f g ∧ Touch e g ∧ ¬Triangle e f g := by
  classical
  constructor
  · intro gp
    exact ⟨⟨p,fp,gp⟩,⟨p,ep,gp⟩,fun h => h.2.2.2 ⟨p,ep,fp,gp⟩⟩
  · rintro ⟨fg,eg,hn⟩
    by_contra gp
    apply hn
    refine ⟨⟨p,ep,fp⟩,fg,eg,?_⟩
    rintro ⟨q,eq,fq,gq⟩
    exact gp ((uniqueCommon ne ep fp eq fq) ▸ gq)

def PreservesTriangles (u : I ≃ I) := ∀ e f g, Triangle e f g ↔ Triangle (u e) (u f) (u g)

private theorem touch_map {u : I ≃ I} (h : PreservesTriangles u) (e f : I) :
    Touch e f ↔ Touch (u e) (u f) := by
  by_cases ne : e = f
  · subst f
    exact ⟨fun _ => ⟨(u e).val.1,.inl rfl,.inl rfl⟩,fun _ => ⟨e.val.1,.inl rfl,.inl rfl⟩⟩
  · rw [touch_iff_triangle ne,touch_iff_triangle (fun eq => ne (u.injective eq))]
    exact ⟨fun ⟨g,hg⟩ => ⟨u g,(h e f g).mp hg⟩,fun ⟨g,hg⟩ =>
      ⟨u.symm g,(h e f (u.symm g)).mpr (by simpa using hg)⟩⟩

private theorem frame (p : ℚ) : ∃ e f : I, e ≠ f ∧ Incident e p ∧ Incident f p := by
  let e : I := ⟨(p,p+1),by dsimp; linarith⟩
  let f : I := ⟨(p,p+2),by dsimp; linarith⟩
  refine ⟨e,f,fun he => ?_,.inl rfl,.inl rfl⟩
  have h := congrArg (fun x : I => x.val.2) he
  dsimp [e,f] at h
  linarith

private theorem point_ext {p q : ℚ} (h : ∀ e, Incident e p → Incident e q) : p = q := by
  obtain ⟨e,f,ne,ep,fp⟩ := frame p
  exact uniqueCommon ne ep fp (h e ep) (h f fp)

private theorem imagePoint {u : I ≃ I} (h : PreservesTriangles u) (p : ℚ) :
    ∃ q, ∀ g, Incident g p ↔ Incident (u g) q := by
  obtain ⟨e,f,ne,ep,fp⟩ := frame p
  obtain ⟨q,eq,fq⟩ := (touch_map h e f).mp ⟨p,ep,fp⟩
  refine ⟨q,fun g => ?_⟩
  rw [star ne ep fp g,star (fun he => ne (u.injective he)) eq fq (u g)]
  exact and_congr (touch_map h f g) (and_congr (touch_map h e g) (not_congr (h e f g)))

/-- Once triangle preservation has been established, the edge permutation
comes from one unique permutation of the endpoint set. No monotonicity of
this permutation is required. -/
theorem induced_endpoint_permutation (u : I ≃ I) (h : PreservesTriangles u) :
    ∃! v : ℚ ≃ ℚ, ∀ e p, Incident e p ↔ Incident (u e) (v p) := by
  classical
  have inv : PreservesTriangles u.symm := fun e f g => by
    simpa using (h (u.symm e) (u.symm f) (u.symm g)).symm
  choose v hv using imagePoint h
  choose w hw using imagePoint inv
  have left (p : ℚ) : w (v p) = p := by
    apply point_ext
    intro e he
    exact (hv p e).mpr ((hw (v p) (u e)).mpr (by simpa using he))
  have right (q : ℚ) : v (w q) = q := by
    apply point_ext
    intro e he
    exact (hw q e).mpr ((hv (w q) (u.symm e)).mpr (by simpa using he))
  refine ⟨⟨v,w,left,right⟩,fun e p => hv p e,?_⟩
  intro t ht
  apply Equiv.ext
  intro p
  apply point_ext
  intro e he
  have hp := (ht (u.symm e) p).mpr (by simpa using he)
  simpa using (hv p (u.symm e)).mp hp

end Allen.Incidence

