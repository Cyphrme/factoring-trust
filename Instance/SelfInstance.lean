-- GENERATED — DO NOT EDIT.
--   Regenerate with: python3 docs/paper/tools/make_appendices.py
--   Source: the claim markers in every section file index.qmd includes.
import Instance.Grades

/-!
# Instance.SelfInstance — the paper, graded by its own calculus

Generated from the paper's claim markers: one entry per claim of the
reviewer's guide, in its order, with the claim's obligation id and
grade. The two theorems check by kernel evaluation that every claim's
grade is the standing calculus's verdict on it, under the
instantiation of `Instance.Grades`: once admitting only the build as
corroborator, once admitting the reader's re-run of an argument too.
-/

namespace Instance.SelfInstance

open Instance.Grades

/-- The paper's claims in the guide's order: obligation id and grade. -/
def claims : List (String × Grade) := [
  ("abstract-engage", .stipulated),  -- a
  ("abs-line", .anonymous),  -- b
  ("abs-grants", .stipulated),  -- c
  ("abs-jointly-necessary", .mechanized),  -- d
  ("abs-arity", .reasoned),  -- e
  ("abs-grammar", .mechanized),  -- f
  ("gram-composition", .mechanized),  -- g
  ("gram-interval", .mechanized),  -- h
  ("gram-two-calculi", .mechanized),  -- i
  ("abs-demonstration", .mechanized),  -- j
  ("abs-liveness-retro", .anonymous),  -- k
  ("abs-break", .mechanized),  -- l
  ("abs-axioms", .mechanized),  -- m
  ("abs-guard", .stipulated),  -- n
  ("intro-engage", .stipulated),  -- o
  ("intro-setting", .stipulated),  -- p
  ("intro-grants", .stipulated),  -- q
  ("intro-thesis", .mechanized),  -- r
  ("intro-axes", .stipulated),  -- s
  ("intro-provenance-frame", .stipulated),  -- t
  ("intro-cells", .mechanized),  -- u
  ("intro-purpose", .stipulated),  -- v
  ("intro-theorem-named", .mechanized),  -- w
  ("intro-instances-named", .mechanized),  -- x
  ("intro-the-line", .anonymous),  -- y
  ("intro-industry", .anonymous),  -- z
  ("intro-discipline-stated", .stipulated),  -- aa
  ("intro-lifting", .anonymous),  -- ab
  ("intro-contributions", .mechanized),  -- ac
  ("intro-lifting", .mechanized),  -- ad
  ("intro-engine-status", .anonymous),  -- ae
  ("intro-contributions", .mechanized),  -- af
  ("intro-contributions", .anonymous),  -- ag
  ("model-engage", .stipulated),  -- ah
  ("model-record", .mechanized),  -- ai
  ("model-strata", .mechanized),  -- aj
  ("model-data-complexity", .stipulated),  -- ak
  ("model-claim-determined", .mechanized),  -- al
  ("model-monotone", .mechanized),  -- am
  ("model-commitment-scheme", .mechanized),  -- an
  ("model-floor", .mechanized),  -- ao
  ("model-floor", .stipulated),  -- ap
  ("model-floor", .mechanized),  -- aq
  ("model-coinages", .stipulated),  -- ar
  ("model-etymology", .anonymous),  -- as
  ("model-branching", .mechanized),  -- at
  ("model-closure", .mechanized),  -- au
  ("model-closure", .mechanized),  -- av
  ("model-two-orders", .mechanized),  -- aw
  ("grammar-engage", .stipulated),  -- ax
  ("gram-ranges", .anonymous),  -- ay
  ("gram-forms", .mechanized),  -- az
  ("gram-strata", .mechanized),  -- ba
  ("gram-fstar", .anonymous),  -- bb
  ("gram-two-calculi", .mechanized),  -- bc
  ("gram-terms", .mechanized),  -- bd
  ("gram-sentences", .mechanized),  -- be
  ("gram-law-persistence", .mechanized),  -- bf
  ("gram-law-surface", .mechanized),  -- bg
  ("gram-law-basis", .mechanized),  -- bh
  ("gram-f1-guard", .mechanized),  -- bi
  ("gram-refutation", .reasoned),  -- bj
  ("gram-healing", .mechanized),  -- bk
  ("gram-design-dial", .reasoned),  -- bl
  ("gram-eligibility", .reasoned),  -- bm
  ("gram-eligibility", .mechanized),  -- bn
  ("gram-eligibility", .anonymous),  -- bo
  ("gram-key-expiry", .mechanized),  -- bp
  ("gram-composition", .mechanized),  -- bq
  ("gram-composition", .mechanized),  -- br
  ("gram-adequacy-claim", .mechanized),  -- bs
  ("gram-adequacy-claim", .reasoned),  -- bt
  ("gram-adequacy-claim", .anonymous),  -- bu
  ("gram-interval", .reasoned),  -- bv
  ("gram-interval", .mechanized),  -- bw
  ("gram-line", .anonymous),  -- bx
  ("trichotomy-engage", .stipulated),  -- by
  ("tri-snap", .mechanized),  -- bz
  ("tri-snap", .mechanized),  -- ca
  ("tri-end", .mechanized),  -- cb
  ("tri-strata", .mechanized),  -- cc
  ("tri-gates", .mechanized),  -- cd
  ("tri-closure", .mechanized),  -- ce
  ("tri-arity", .reasoned),  -- cf
  ("tri-adequacy", .anonymous),  -- cg
  ("tri-adequacy", .mechanized),  -- ch
  ("tri-adequacy", .reasoned),  -- ci
  ("tri-adequacy", .mechanized),  -- cj
  ("corollaries-engage", .stipulated),  -- ck
  ("cor-eon", .mechanized),  -- cl
  ("cor-eon", .mechanized),  -- cm
  ("cor-eon", .anonymous),  -- cn
  ("cor-ealm", .mechanized),  -- co
  ("cor-calm-cap", .mechanized),  -- cp
  ("cor-calm-cap", .reasoned),  -- cq
  ("cor-calm-cap", .anonymous),  -- cr
  ("cor-restriction", .mechanized),  -- cs
  ("cor-break", .mechanized),  -- ct
  ("cor-eusynopsis-not-axis", .mechanized),  -- cu
  ("cor-eusynopsis-not-axis", .reasoned),  -- cv
  ("cor-forced-minimal", .reasoned),  -- cw
  ("cor-laws-proved", .mechanized),  -- cx
  ("cor-lifting", .mechanized),  -- cy
  ("instances-engage", .stipulated),  -- cz
  ("inst-class-named", .anonymous),  -- da
  ("inst-class-named", .mechanized),  -- db
  ("inst-class", .stipulated),  -- dc
  ("inst-class", .mechanized),  -- dd
  ("inst-class", .reasoned),  -- de
  ("inst-class", .anonymous),  -- df
  ("inst-axes", .mechanized),  -- dg
  ("inst-constructed", .mechanized),  -- dh
  ("inst-bound", .reasoned),  -- di
  ("inst-bound", .mechanized),  -- dj
  ("inst-bound", .anonymous),  -- dk
  ("inst-consistency", .mechanized),  -- dl
  ("inst-scale", .anonymous),  -- dm
  ("inst-currency", .reasoned),  -- dn
  ("inst-currency", .mechanized),  -- do
  ("inst-currency", .anonymous),  -- dp
  ("inst-why-eusynoptic-proofs", .reasoned),  -- dq
  ("inst-ads-line", .anonymous),  -- dr
  ("inst-practical-natural", .anonymous),  -- ds
  ("inst-identity", .mechanized),  -- dt
  ("inst-identity", .anonymous),  -- du
  ("inst-identity-residue", .reasoned),  -- dv
  ("inst-identity-joint", .mechanized),  -- dw
  ("inst-surety", .mechanized),  -- dx
  ("inst-ceiling-nesting", .mechanized),  -- dy
  ("inst-ceiling-objective", .reasoned),  -- dz
  ("self-instance-guard", .stipulated),  -- ea
  ("self-instance-classify", .reasoned),  -- eb
  ("self-instance-basis", .mechanized),  -- ec
  ("self-instance-classify", .reasoned),  -- ed
  ("related-work-engage", .stipulated),  -- ee
  ("rw-question-not-posed", .anonymous),  -- ef
  ("rw-by-coordinate", .anonymous),  -- eg
  ("rw-concession", .anonymous),  -- eh
  ("rw-concession", .reasoned),  -- ei
  ("rw-trust-literatures", .anonymous),  -- ej
  ("rw-near-compositions", .anonymous),  -- ek
  ("rw-near-compositions", .mechanized),  -- el
  ("rw-lifting", .anonymous),  -- em
  ("rw-lifting", .mechanized),  -- en
  ("field-engage", .stipulated),  -- eo
  ("field-table", .anonymous),  -- ep
  ("field-nix", .anonymous),  -- eq
  ("field-nix", .reasoned),  -- er
  ("field-table", .anonymous),  -- es
  ("field-table", .reasoned),  -- et
  ("scope-guard", .mechanized),  -- eu
  ("scope-guard", .reasoned),  -- ev
  ("scope-guard", .anonymous),  -- ew
  ("scope-engage", .stipulated),  -- ex
  ("scope-guard", .anonymous),  -- ey
  ("scope-guard", .reasoned),  -- ez
  ("scope-guard", .reasoned),  -- fa
  ("scope-guard", .stipulated),  -- fb
  ("scope-one-message", .anonymous),  -- fc
  ("scope-no-prover", .reasoned),  -- fd
  ("scope-polynomial-stratum", .reasoned),  -- fe
  ("scope-polynomial-stratum", .mechanized),  -- ff
  ("scope-binding", .mechanized),  -- fg
  ("scope-representation-reading", .mechanized),  -- fh
  ("scope-classifies-nothing", .anonymous),  -- fi
  ("scope-commitment-source", .reasoned),  -- fj
  ("scope-commitment-source", .mechanized),  -- fk
  ("scope-commitment-source", .reasoned),  -- fl
  ("scope-commitment-source", .anonymous),  -- fm
  ("scope-one-vouch", .mechanized),  -- fn
  ("scope-out", .stipulated),  -- fo
  ("future-work-engage", .stipulated),  -- fp
  ("fw-tree-records", .reasoned),  -- fq
  ("fw-tree-records", .stipulated),  -- fr
  ("fw-crypto", .mechanized),  -- fs
  ("fw-crypto", .stipulated),  -- ft
  ("fw-crypto", .anonymous),  -- fu
  ("fw-distsys", .reasoned),  -- fv
  ("fw-distsys", .stipulated),  -- fw
  ("fw-distsys", .anonymous),  -- fx
  ("fw-db-kr", .anonymous),  -- fy
  ("fw-epistemic", .anonymous),  -- fz
  ("fw-lifting", .mechanized),  -- ga
  ("fw-lifting", .stipulated),  -- gb
  ("fw-growth-model", .anonymous),  -- gc
  ("fw-security", .stipulated),  -- gd
  ("fw-engine", .anonymous),  -- ge
  ("fw-law", .anonymous),  -- gf
  ("fw-companions", .stipulated),  -- gg
  ("conclusion-engage", .mechanized),  -- gh
  ("conclusion-engage", .stipulated),  -- gi
  ("concl-the-line-closed", .stipulated),  -- gj
  ("ack-write", .stipulated),  -- gk
  ("ack-write", .anonymous)  -- gl
]

/-- **The grades are the calculus's verdicts, admitting only the
    build.** Stipulated claims are imported, anonymous ones
    unestablished, cited and reasoned ones vouched, mechanized ones
    closed. -/
theorem grades_machineOnly :
    verdicts machineOnly claims = claims.map (fun c => c.2.bucket false) := by
  decide +kernel

/-- **The grades are the calculus's verdicts, admitting the reader's
    re-run.** As `grades_machineOnly`, except that reasoned claims
    are closed. -/
theorem grades_readerAdmitting :
    verdicts readerAdmitting claims = claims.map (fun c => c.2.bucket true) := by
  decide +kernel

end Instance.SelfInstance
