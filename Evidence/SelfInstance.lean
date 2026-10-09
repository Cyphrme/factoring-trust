-- GENERATED — DO NOT EDIT.
--   Regenerate with: python3 docs/paper/tools/make_appendices.py
--   Source: the claim markers in every section file index.qmd includes.
import Evidence.Grades

/-!
# Evidence.SelfInstance — the paper, graded by its own model

Generated from the paper's claim markers: one entry per claim of the
reviewer's guide, in its order, with the claim's obligation id and
grade. The two theorems check by kernel evaluation that every claim's
grade is `Evidence.classify`'s verdict on it, under the
instantiation of `Evidence.Grades`: once admitting only the build as
corroborator, once admitting the reader's re-run of an argument too.
-/

namespace Evidence.SelfInstance

open Evidence.Grades

/-- The paper's claims in the guide's order: obligation id and grade. -/
def claims : List (String × Grade) := [
  ("abstract-engage", .given),  -- a
  ("abs-line", .anonymous),  -- b
  ("abs-grants", .given),  -- c
  ("abs-jointly-necessary", .mechanized),  -- d
  ("abs-arity", .reasoned),  -- e
  ("abs-grammar", .anonymous),  -- f
  ("gram-composition", .mechanized),  -- g
  ("gram-interval", .mechanized),  -- h
  ("gram-two-calculi", .mechanized),  -- i
  ("abs-demonstration", .mechanized),  -- j
  ("abs-liveness-retro", .anonymous),  -- k
  ("abs-break", .mechanized),  -- l
  ("abs-axioms", .mechanized),  -- m
  ("abs-guard", .given),  -- n
  ("intro-engage", .given),  -- o
  ("intro-setting", .given),  -- p
  ("intro-grants", .given),  -- q
  ("intro-thesis", .mechanized),  -- r
  ("intro-axes", .given),  -- s
  ("intro-provenance-frame", .given),  -- t
  ("intro-cells", .mechanized),  -- u
  ("intro-purpose", .given),  -- v
  ("intro-theorem-named", .mechanized),  -- w
  ("intro-instances-named", .mechanized),  -- x
  ("intro-the-line", .anonymous),  -- y
  ("intro-industry", .anonymous),  -- z
  ("intro-discipline-stated", .given),  -- aa
  ("intro-lifting", .anonymous),  -- ab
  ("intro-contributions", .anonymous),  -- ac
  ("intro-lifting", .mechanized),  -- ad
  ("intro-engine-status", .anonymous),  -- ae
  ("intro-contributions", .anonymous),  -- af
  ("intro-contributions", .anonymous),  -- ag
  ("asm-grants", .given),  -- ah
  ("asm-grant-one", .mechanized),  -- ai
  ("asm-deployed", .vouched),  -- aj
  ("asm-grant-two", .reasoned),  -- ak
  ("asm-count", .mechanized),  -- al
  ("asm-adversary", .given),  -- am
  ("asm-bounds", .given),  -- an
  ("model-engage", .given),  -- ao
  ("model-thread", .mechanized),  -- ap
  ("model-forced", .mechanized),  -- aq
  ("model-free", .reasoned),  -- ar
  ("char-engage", .given),  -- as
  ("char-legs", .mechanized),  -- at
  ("char-cap", .reasoned),  -- au
  ("char-write-once", .mechanized),  -- av
  ("char-main", .mechanized),  -- aw
  ("char-noncrossing", .mechanized),  -- ax
  ("char-representation", .mechanized),  -- ay
  ("char-owners", .mechanized),  -- az
  ("char-uniqueness", .mechanized),  -- ba
  ("char-rank", .mechanized),  -- bb
  ("char-cube", .mechanized),  -- bc
  ("char-complete", .mechanized),  -- bd
  ("char-three", .reasoned),  -- be
  ("char-error", .reasoned),  -- bf
  ("asm-pullback", .mechanized),  -- bg
  ("asm-pullback-reading", .reasoned),  -- bh
  ("char-limits", .mechanized),  -- bi
  ("asm-priced", .reasoned),  -- bj
  ("char-prior", .vouched),  -- bk
  ("rep-engage", .mechanized),  -- bl
  ("rep-faces", .mechanized),  -- bm
  ("rep-rice", .vouched),  -- bn
  ("rep-eon", .vouched),  -- bo
  ("rep-repair", .mechanized),  -- bp
  ("rep-exit-rule", .reasoned),  -- bq
  ("rep-exits", .vouched),  -- br
  ("rep-representation", .mechanized),  -- bs
  ("rep-asymmetry", .mechanized),  -- bt
  ("rep-open", .mechanized),  -- bu
  ("log-engage", .given),  -- bv
  ("log-normal-form", .mechanized),  -- bw
  ("log-structure", .mechanized),  -- bx
  ("log-erasure", .mechanized),  -- by
  ("log-independent", .reasoned),  -- bz
  ("log-width-credit", .vouched),  -- ca
  ("log-width", .mechanized),  -- cb
  ("log-width-not-fold", .vouched),  -- cc
  ("log-recombining", .vouched),  -- cd
  ("log-boundary", .mechanized),  -- ce
  ("log-eusynoptic", .mechanized),  -- cf
  ("log-engine", .anonymous),  -- cg
  ("log-key-expiry", .mechanized),  -- ch
  ("log-handoff", .given),  -- ci
  ("related-work-engage", .given),  -- cj
  ("rw-question-not-posed", .anonymous),  -- ck
  ("rw-by-coordinate", .anonymous),  -- cl
  ("rw-concession", .anonymous),  -- cm
  ("rw-concession", .reasoned),  -- cn
  ("rw-trust-literatures", .anonymous),  -- co
  ("rw-near-compositions", .anonymous),  -- cp
  ("rw-near-compositions", .mechanized),  -- cq
  ("rw-lifting", .anonymous),  -- cr
  ("rw-lifting", .mechanized),  -- cs
  ("field-engage", .given),  -- ct
  ("field-table", .anonymous),  -- cu
  ("field-nix", .anonymous),  -- cv
  ("field-nix", .reasoned),  -- cw
  ("field-table", .anonymous),  -- cx
  ("field-table", .reasoned),  -- cy
  ("scope-guard", .mechanized),  -- cz
  ("scope-guard", .reasoned),  -- da
  ("scope-guard", .anonymous),  -- db
  ("scope-engage", .given),  -- dc
  ("scope-guard", .anonymous),  -- dd
  ("scope-guard", .reasoned),  -- de
  ("scope-guard", .reasoned),  -- df
  ("scope-guard", .given),  -- dg
  ("scope-one-message", .anonymous),  -- dh
  ("scope-no-prover", .reasoned),  -- di
  ("scope-polynomial-stratum", .reasoned),  -- dj
  ("scope-polynomial-stratum", .mechanized),  -- dk
  ("scope-binding", .mechanized),  -- dl
  ("scope-representation-reading", .mechanized),  -- dm
  ("scope-classifies-nothing", .anonymous),  -- dn
  ("scope-commitment-source", .reasoned),  -- do
  ("scope-commitment-source", .mechanized),  -- dp
  ("scope-commitment-source", .reasoned),  -- dq
  ("scope-commitment-source", .anonymous),  -- dr
  ("scope-one-vouch", .mechanized),  -- ds
  ("scope-out", .given),  -- dt
  ("future-work-engage", .given),  -- du
  ("fw-tree-records", .reasoned),  -- dv
  ("fw-tree-records", .given),  -- dw
  ("fw-crypto", .mechanized),  -- dx
  ("fw-crypto", .given),  -- dy
  ("fw-crypto", .anonymous),  -- dz
  ("fw-distsys", .reasoned),  -- ea
  ("fw-distsys", .given),  -- eb
  ("fw-distsys", .anonymous),  -- ec
  ("fw-db-kr", .anonymous),  -- ed
  ("fw-epistemic", .anonymous),  -- ee
  ("fw-lifting", .mechanized),  -- ef
  ("fw-lifting", .given),  -- eg
  ("fw-growth-model", .anonymous),  -- eh
  ("fw-security", .given),  -- ei
  ("fw-engine", .anonymous),  -- ej
  ("fw-law", .anonymous),  -- ek
  ("fw-companions", .given),  -- el
  ("conclusion-engage", .mechanized),  -- em
  ("conclusion-engage", .given),  -- en
  ("concl-the-line-closed", .given),  -- eo
  ("ack-write", .given),  -- ep
  ("ack-write", .anonymous)  -- eq
]

/-- **The grades are the classifier's verdicts, admitting only the
    build.** Given claims are given, anonymous ones
    unestablished, vouched and reasoned ones vouched, mechanized ones
    closed. -/
theorem grades_machineOnly :
    verdicts machineOnly claims = claims.map (fun c => c.2.bucket false) := by
  decide +kernel

/-- **The grades are the classifier's verdicts, admitting the reader's
    re-run.** As `grades_machineOnly`, except that reasoned claims
    are closed. -/
theorem grades_readerAdmitting :
    verdicts readerAdmitting claims = claims.map (fun c => c.2.bucket true) := by
  decide +kernel

end Evidence.SelfInstance
