${
  rmscballss.1 $e |- ( ph -> P e. CC ) $.
  rmscballss.2 $e |- ( ph -> R e. RR+ ) $.
  $( A ball about a complex point is a subset of the complex plane. $)
  rmscballss $p |- ( ph -> ( P ( ball ` ( abs o. - ) ) R ) C_ CC ) $=
    wph cabs cmin ccom cc cxmet cfv wcel cP cc wcel cR cxr wcel cP cR cabs
      cmin ccom cbl cfv co cc wss cabs cmin ccom cc cxmet cfv wcel wph cnxmet
      a1i rmscballss.1 wph cR rmscballss.2 rpxrd cabs cmin ccom cP cR cc blssm
      syl3anc $.
$}

${
  rmscballop.1 $e |- ( ph -> P e. CC ) $.
  rmscballop.2 $e |- ( ph -> R e. RR+ ) $.
  $( Every positive-radius Euclidean ball is open in the usual complex
    topology. $)
  rmscballop $p |- ( ph -> ( P ( ball ` ( abs o. - ) ) R ) e. ( TopOpen `
    CCfld ) ) $=
    wph cabs cmin ccom cc cxmet cfv wcel cP cc wcel cR cxr wcel cP cR cabs
      cmin ccom cbl cfv co ccnfld ctopn cfv wcel cabs cmin ccom cc cxmet cfv
      wcel wph cnxmet a1i rmscballop.1 wph cR rmscballop.2 rpxrd cabs cmin
      ccom cP cR ccnfld ctopn cfv cc ccnfld ctopn cfv ccnfld ctopn cfv eqid
      cnfldtopn blopn syl3anc $.
$}

${
  rmscball.1 $e |- ( ph -> P e. CC ) $.
  rmscball.2 $e |- ( ph -> R e. RR+ ) $.
  rmscball.3 $e |- ( ph -> Z e. CC ) $.
  $( Distance test for membership in a positive-radius ball. $)
  rmscball $p |- ( ph -> ( Z e. ( P ( ball ` ( abs o. - ) ) R ) <-> ( abs ` (
    Z - P ) ) < R ) ) $=
    wph cZ cP cR cabs cmin ccom cbl cfv co wcel cZ cP cabs cmin ccom co cR clt
      wbr cZ cP cmin co cabs cfv cR clt wbr wph cabs cmin ccom cc cxmet cfv
      wcel cR cxr wcel cP cc wcel cZ cc wcel cZ cP cR cabs cmin ccom cbl cfv
      co wcel cZ cP cabs cmin ccom co cR clt wbr wb cabs cmin ccom cc cxmet
      cfv wcel wph cnxmet a1i wph cR rmscball.2 rpxrd rmscball.1 rmscball.3 cZ
      cabs cmin ccom cP cR cc elbl3 syl22anc wph cZ cP cabs cmin ccom co cZ cP
      cmin co cabs cfv cR clt wph cZ cc wcel cP cc wcel cZ cP cabs cmin ccom
      co cZ cP cmin co cabs cfv wceq rmscball.3 rmscball.1 cZ cP cabs cmin
      ccom cabs cmin ccom eqid cnmetdval syl2anc breq1d bitrd $.
$}

${
  rmscball0.1 $e |- ( ph -> R e. RR+ ) $.
  rmscball0.2 $e |- ( ph -> Z e. CC ) $.
  $( Membership in a ball about zero is a strict radial inequality. $)
  rmscball0 $p |- ( ph -> ( Z e. ( 0 ( ball ` ( abs o. - ) ) R ) <-> ( abs ` Z
    ) < R ) ) $=
    wph cZ cc0 cR cabs cmin ccom cbl cfv co wcel cZ cc0 cmin co cabs cfv cR
      clt wbr cZ cabs cfv cR clt wbr wph cc0 cR cZ wph 0cnd rmscball0.1
      rmscball0.2 rmscball wph cZ cc0 cmin co cabs cfv cZ cabs cfv cR clt wph
      cZ cc0 cmin co cZ cabs wph cZ rmscball0.2 subid1d fveq2d breq1d bitrd $.
$}

${
  rmscssint.1 $e |- ( ph -> X C_ CC ) $.
  rmscssint.2 $e |- ( ph -> O e. ( TopOpen ` CCfld ) ) $.
  rmscssint.3 $e |- ( ph -> O C_ X ) $.
  $( An open subset is contained in the interior. $)
  rmscssint $p |- ( ph -> O C_ ( ( int ` ( TopOpen ` CCfld ) ) ` X ) ) $=
    wph ccnfld ctopn cfv ctop wcel cX cc wss cO ccnfld ctopn cfv wcel cO cX
      wss cO cX ccnfld ctopn cfv cnt cfv cfv wss ccnfld ctopn cfv ctop wcel
      wph ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop a1i rmscssint.1
      rmscssint.2 rmscssint.3 cX ccnfld ctopn cfv cO cc unicntop ssntr
      syl22anc $.
$}

${
  $d z L $.
  $d x z $.
  $d x L $.
  $d x X $.
  $d x ph $.
  rmsckball.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o. -
    ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) ( abs
    o. - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1 ) )
    ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / ( L +
    1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckball.2 $e |- ( ph -> L e. RR ) $.
  rmsckball.3 $e |- ( ph -> 1 < L ) $.
  $( The open ball of inner radius lies inside the interior of the four-disk
    scan layer. $)
  rmsckball $p |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) ( ( L - 1 ) / ( L + 1 )
    ) ) C_ ( ( int ` ( TopOpen ` CCfld ) ) ` X ) ) $=
    wph cc0 cL c1 cmin co cL c1 caddc co cdiv co cabs cmin ccom cbl cfv co cX
      wph vz cL cX rmsckball.1 rmsckball.2 rmsckball.3 rmsckss wph cc0 cL c1
      cmin co cL c1 caddc co cdiv co wph 0cnd wph cL rmsckball.2 rmsckball.3
      rmscrhop rmscballop wph vx cc0 cL c1 cmin co cL c1 caddc co cdiv co cabs
      cmin ccom cbl cfv co cX wph vx cv cc0 cL c1 cmin co cL c1 caddc co cdiv
      co cabs cmin ccom cbl cfv co wcel wa vz cL cX vx cv wph cX c1 cL c1
      caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle
      wbr vz cc crab c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL
      cL c1 caddc co cdiv co cle wbr vz cc crab cin ci cL c1 caddc co cdiv co
      vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ci
      cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab cin cin wceq vx cv cc0 cL c1 cmin co cL c1
      caddc co cdiv co cabs cmin ccom cbl cfv co wcel rmsckball.1 adantr wph
      cL cr wcel vx cv cc0 cL c1 cmin co cL c1 caddc co cdiv co cabs cmin ccom
      cbl cfv co wcel rmsckball.2 adantr wph c1 cL clt wbr vx cv cc0 cL c1
      cmin co cL c1 caddc co cdiv co cabs cmin ccom cbl cfv co wcel
      rmsckball.3 adantr wph cc0 cL c1 cmin co cL c1 caddc co cdiv co cabs
      cmin ccom cbl cfv co cc vx cv wph cc0 cL c1 cmin co cL c1 caddc co cdiv
      co wph 0cnd wph cL rmsckball.2 rmsckball.3 rmscrhop rmscballss sselda
      wph vx cv cc0 cL c1 cmin co cL c1 caddc co cdiv co cabs cmin ccom cbl
      cfv co wcel wa vx cv cabs cfv cL c1 cmin co cL c1 caddc co cdiv co wph
      vx cv cc0 cL c1 cmin co cL c1 caddc co cdiv co cabs cmin ccom cbl cfv co
      wcel wa vx cv wph cc0 cL c1 cmin co cL c1 caddc co cdiv co cabs cmin
      ccom cbl cfv co cc vx cv wph cc0 cL c1 cmin co cL c1 caddc co cdiv co
      wph 0cnd wph cL rmsckball.2 rmsckball.3 rmscrhop rmscballss sselda
      abscld wph vx cv cc0 cL c1 cmin co cL c1 caddc co cdiv co cabs cmin ccom
      cbl cfv co wcel wa cL c1 cmin co cL c1 caddc co cdiv co wph cL c1 cmin
      co cL c1 caddc co cdiv co crp wcel vx cv cc0 cL c1 cmin co cL c1 caddc
      co cdiv co cabs cmin ccom cbl cfv co wcel wph cL rmsckball.2 rmsckball.3
      rmscrhop adantr rpred wph vx cv cc0 cL c1 cmin co cL c1 caddc co cdiv co
      cabs cmin ccom cbl cfv co wcel wa vx cv cc0 cL c1 cmin co cL c1 caddc co
      cdiv co cabs cmin ccom cbl cfv co wcel vx cv cabs cfv cL c1 cmin co cL
      c1 caddc co cdiv co clt wbr wph vx cv cc0 cL c1 cmin co cL c1 caddc co
      cdiv co cabs cmin ccom cbl cfv co wcel simpr wph vx cv cc0 cL c1 cmin co
      cL c1 caddc co cdiv co cabs cmin ccom cbl cfv co wcel wa cL c1 cmin co
      cL c1 caddc co cdiv co vx cv wph cL c1 cmin co cL c1 caddc co cdiv co
      crp wcel vx cv cc0 cL c1 cmin co cL c1 caddc co cdiv co cabs cmin ccom
      cbl cfv co wcel wph cL rmsckball.2 rmsckball.3 rmscrhop adantr wph cc0
      cL c1 cmin co cL c1 caddc co cdiv co cabs cmin ccom cbl cfv co cc vx cv
      wph cc0 cL c1 cmin co cL c1 caddc co cdiv co wph 0cnd wph cL rmsckball.2
      rmsckball.3 rmscrhop rmscballss sselda rmscball0 mpbid ltled rmsckinner
      ssd rmscssint $.
$}

${
  $d z L $.
  $d z Z $.
  rmsckint.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o. -
    ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) ( abs
    o. - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1 ) )
    ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / ( L +
    1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckint.2 $e |- ( ph -> L e. RR ) $.
  rmsckint.3 $e |- ( ph -> 1 < L ) $.
  rmsckint.4 $e |- ( ph -> Z e. CC ) $.
  rmsckint.5 $e |- ( ph -> ( abs ` Z ) < ( ( L - 1 ) / ( L + 1 ) ) ) $.
  $( A strict radial bound gives an interior point. $)
  rmsckint $p |- ( ph -> Z e. ( ( int ` ( TopOpen ` CCfld ) ) ` X ) ) $=
    wph cc0 cL c1 cmin co cL c1 caddc co cdiv co cabs cmin ccom cbl cfv co cX
      ccnfld ctopn cfv cnt cfv cfv cZ wph vz cL cX rmsckint.1 rmsckint.2
      rmsckint.3 rmsckball wph cZ cc0 cL c1 cmin co cL c1 caddc co cdiv co
      cabs cmin ccom cbl cfv co wcel cZ cabs cfv cL c1 cmin co cL c1 caddc co
      cdiv co clt wbr rmsckint.5 wph cL c1 cmin co cL c1 caddc co cdiv co cZ
      wph cL rmsckint.2 rmsckint.3 rmscrhop rmsckint.4 rmscball0 mpbird sseldd
      $.
$}

${
  $d z L $.
  rmsckzero.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o. -
    ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) ( abs
    o. - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1 ) )
    ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / ( L +
    1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckzero.2 $e |- ( ph -> L e. RR ) $.
  rmsckzero.3 $e |- ( ph -> 1 < L ) $.
  $( The origin is an interior point at every level greater than one. $)
  rmsckzero $p |- ( ph -> 0 e. ( ( int ` ( TopOpen ` CCfld ) ) ` X ) ) $=
    wph vz cL cX cc0 rmsckzero.1 rmsckzero.2 rmsckzero.3 wph 0cnd wph cc0 cabs
      cfv cc0 cL c1 cmin co cL c1 caddc co cdiv co clt abs0 wph cL c1 cmin co
      cL c1 caddc co cdiv co wph cL rmsckzero.2 rmsckzero.3 rmscrhop rpgt0d
      eqbrtrid rmsckint $.
$}

${
  $d z L $.
  rmsckfront.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o.
    - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) (
    abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1
    ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / (
    L + 1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckfront.2 $e |- ( ph -> L e. RR ) $.
  rmsckfront.3 $e |- ( ph -> 1 < L ) $.
  $( Closedness identifies the topological boundary with the layer minus its
    interior. $)
  rmsckfront $p |- ( ph -> ( ( ( cls ` ( TopOpen ` CCfld ) ) ` X ) i^i ( ( cls
    ` ( TopOpen ` CCfld ) ) ` ( CC \ X ) ) ) = ( X \ ( ( int ` ( TopOpen `
    CCfld ) ) ` X ) ) ) $=
    wph cX ccnfld ctopn cfv ccl cfv cfv cc cX cdif ccnfld ctopn cfv ccl cfv
      cfv cin cX ccnfld ctopn cfv ccl cfv cfv cX ccnfld ctopn cfv cnt cfv cfv
      cdif cX cX ccnfld ctopn cfv cnt cfv cfv cdif wph ccnfld ctopn cfv ctop
      wcel cX cc wss cX ccnfld ctopn cfv ccl cfv cfv cc cX cdif ccnfld ctopn
      cfv ccl cfv cfv cin cX ccnfld ctopn cfv ccl cfv cfv cX ccnfld ctopn cfv
      cnt cfv cfv cdif wceq ccnfld ctopn cfv ctop wcel wph ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop a1i wph vz cL cX rmsckfront.1
      rmsckfront.2 rmsckfront.3 rmsckss cX ccnfld ctopn cfv cc unicntop topbnd
      syl2anc wph cX ccnfld ctopn cfv ccl cfv cfv cX cX ccnfld ctopn cfv cnt
      cfv cfv wph cX ccnfld ctopn cfv ccld cfv wcel cX ccnfld ctopn cfv ccl
      cfv cfv cX wceq wph vz cL cX rmsckfront.1 rmsckfront.2 rmsckfront.3
      rmsckcl cX ccnfld ctopn cfv cldcls syl difeq1d eqtrd $.
$}

${
  $d z L $.
  rmscknonzero.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs
    o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) (
    abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1
    ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / (
    L + 1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmscknonzero.2 $e |- ( ph -> L e. RR ) $.
  rmscknonzero.3 $e |- ( ph -> 1 < L ) $.
  rmscknonzero.4 $e |- ( ph -> Z e. ( X \ ( ( int ` ( TopOpen ` CCfld ) ) ` X
    ) ) ) $.
  $( No point of the scan boundary can be the origin. $)
  rmscknonzero $p |- ( ph -> Z =/= 0 ) $=
    wph cZ cc0 wph cZ cc0 wceq cZ cX ccnfld ctopn cfv cnt cfv cfv wcel wph cZ
      cX cX ccnfld ctopn cfv cnt cfv cfv cdif wcel cZ cX ccnfld ctopn cfv cnt
      cfv cfv wcel wn rmscknonzero.4 cZ cX cX ccnfld ctopn cfv cnt cfv cfv
      eldifn syl wph cZ cc0 wceq wa cZ cc0 cX ccnfld ctopn cfv cnt cfv cfv wph
      cZ cc0 wceq simpr wph cc0 cX ccnfld ctopn cfv cnt cfv cfv wcel cZ cc0
      wceq wph vz cL cX rmscknonzero.1 rmscknonzero.2 rmscknonzero.3 rmsckzero
      adantr eqeltrd mtand neqned $.
$}
