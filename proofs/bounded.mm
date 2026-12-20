${
  $d l A $.
  $d l F $.
  $d l t $.
  $d l q $.
  $d l g $.
  $d l Y $.
  $d d A $.
  $d d F $.
  $d d t $.
  $d d q $.
  $d d g $.
  $d d Y $.
  $d l d $.
  $d t A $.
  $d t F $.
  $d t X $.
  $d t Y $.
  $d t ph $.
  $d t C $.
  $d q A $.
  $d q F $.
  $d q X $.
  $d q Y $.
  $d q ph $.
  $d q C $.
  $d g A $.
  $d g F $.
  $d g X $.
  $d g Y $.
  $d g ph $.
  $d g C $.
  $d t q g $.
  $d z Y $.
  rmcorrect.def $e |- C = { d e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | (
    ( d ` 0 ) = 0 /\ A C_ dom ( CC _D d ) /\ E. l e. ( ( 0 ( ball ` ( abs o. -
    ) ) 1 ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) ( ( 0 ( ball ` ( abs o. - ) )
    1 ) C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I |` A ) ) ) } $.
  rmcorrect.op $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmcorrect.sc $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmcorrect.z $e |- ( ph -> 0 e. A ) $.
  rmcorrect.x $e |- ( ph -> X e. A ) $.
  rmcorrect.cov $e |- ( ph -> ( z e. ( CC \ { 0 } ) |-> ( z ^ 2 ) ) e. ( ( (
    TopOpen ` CCfld ) |`t ( CC \ { 0 } ) ) CovMap ( ( TopOpen ` CCfld ) |`t (
    CC \ { 0 } ) ) ) ) $.
  rmcorrect.mem $e |- ( ph -> F e. C ) $.
  rmcorrect.om $e |- ( ph -> Y e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ ran F )
    ) $.
  $( An omitted value gives a competitor in the paired family. The square-root
    branch is obtained by lifting the radicand, with the covering premise
    explicit. $)
  rmcorrect $p |- ( ph -> E. g e. C ( F ` X ) = ( ( g ` X ) x. ( ( ( ( 2 x. (
    sqrt ` ( abs ` Y ) ) ) / ( 1 + ( abs ` Y ) ) ) - ( ( * ` ( Y / ( abs ` Y )
    ) ) x. ( g ` X ) ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` ( abs ` Y ) ) ) / ( 1 + (
    abs ` Y ) ) ) x. ( ( * ` ( Y / ( abs ` Y ) ) ) x. ( g ` X ) ) ) ) ) ) ) $=
    wph vt cA cC vg cF cX cY vq vd vl rmcorrect.def rmcorrect.op rmcorrect.z
      rmcorrect.x rmcorrect.mem rmcorrect.om wph vz vt cA cY cY cabs cfv cdiv
      co ccj cfv cY cabs cfv cF vq wph cY wph cF cY wph cA cc0 c1 cabs cmin
      ccom cbl cfv co cC cF vd vl rmcorrect.def rmcorrect.op wph rmts206
      rmcorrect.mem rmcorrect.z rmpairz rmcorrect.om rmmisscn abscld wph cY
      cabs cfv wph cY wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF
      vd vl rmcorrect.def rmcorrect.op wph rmts206 rmcorrect.mem rmcorrect.z
      rmpairz rmcorrect.om rmmisscn wph cF cY wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cC cF vd vl rmcorrect.def rmcorrect.op wph rmts206 rmcorrect.mem
      rmcorrect.z rmpairz rmcorrect.om rmmissnz absrpcld rpgt0d wph cF cY wph
      cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmcorrect.def
      rmcorrect.op wph rmts206 rmcorrect.mem rmcorrect.z rmpairz rmcorrect.om
      rmmisslt wph cY wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF
      vd vl rmcorrect.def rmcorrect.op wph rmts206 rmcorrect.mem rmcorrect.z
      rmpairz rmcorrect.om rmmisscn wph cF cY wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cC cF vd vl rmcorrect.def rmcorrect.op wph rmts206 rmcorrect.mem
      rmcorrect.z rmpairz rmcorrect.om rmmissnz rmexargcl wph cY wph cF cY wph
      cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmcorrect.def
      rmcorrect.op wph rmts206 rmcorrect.mem rmcorrect.z rmpairz rmcorrect.om
      rmmisscn wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl
      rmcorrect.def rmcorrect.op wph rmts206 rmcorrect.mem rmcorrect.z rmpairz
      rmcorrect.om rmmissnz rmexarg wph cA cc0 c1 cabs cmin ccom cbl cfv co cC
      cF vd vl rmcorrect.def rmcorrect.op wph rmts206 rmcorrect.mem rmcandf
      wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmcorrect.def
      rmcorrect.op wph rmts206 rmcorrect.mem rmcandhol rmcorrect.z wph cA cc0
      c1 cabs cmin ccom cbl cfv co cC cF vd vl rmcorrect.def rmcorrect.op wph
      rmts206 rmcorrect.mem rmcand0 wph cF cY wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cC cF vd vl rmcorrect.def rmcorrect.op wph rmts206 rmcorrect.mem
      rmcorrect.z rmpairz rmcorrect.om rmmissrad rmcorrect.op rmcorrect.sc
      rmcorrect.cov rmblfactor rmstep $.
$}
${
  rmjointcut046.1 $e |- ( ph -> ch ) $.
  $( Shared derivation using syl, simpll. $)
  rmjointcut046 $p |- ( ( ( ph /\ x e. A ) /\ ps ) -> ch ) $=
    wph vx cv cA wcel wa wps wa wph wch wph vx cv cA wcel wps simpll
      rmjointcut046.1 syl $.
$}
${
  $d B y $.
  $d B z $.
  $d C y $.
  $d C z $.
  $d ph x $.
  $d x y $.
  $d x z $.
  $d y z $.
  rmgd028.1 $e |- ( ph -> E. x e. A ( ps /\ ch ) ) $.
  rmgd028.2 $e |- A = { y e. ( C ^m B ) | ( ( y ` 0 ) = 0 /\ B C_ dom ( CC _D
    y ) /\ E. z e. ( C ^m C ) ( C C_ dom ( CC _D z ) /\ ( z o. y ) = ( _I |` B
    ) ) ) } $.
  rmgd028.3 $e |- ( ( ( ph /\ x e. A ) /\ ( ps /\ ch ) ) -> B e. ( TopOpen `
    CCfld ) ) $.
  rmgd028.4 $e |- ( ( ( ph /\ x e. A ) /\ ( ps /\ ch ) ) -> C e. ( TopOpen `
    CCfld ) ) $.
  rmgd028.5 $e |- ( ( ( ph /\ x e. A ) /\ ( ps /\ ch ) ) -> x e. A ) $.
  rmgd028.6 $e |- ( ( ( ph /\ x e. A ) /\ ( ps /\ ch ) ) -> C C_ CC ) $.
  rmgd028.7 $e |- ( ( ( ph /\ x e. A ) /\ ( ps /\ ch ) ) -> x : B -1-1-onto->
    C ) $.
  $( Shared derivation using mpd, rexlimd, nfv, nfe1, ex. $)
  rmgd028 $p |- ( ph -> E. x ( ps /\ B C_ dom ( CC _D x ) /\ C C_ dom ( CC _D
    `' x ) ) ) $=
    wph wps wch wa vx cA wrex wps cB cc vx cv cdv co cdm wss cC cc vx cv ccnv
      cdv co cdm wss w3a vx wex rmgd028.1 wph wps wch wa wps cB cc vx cv cdv
      co cdm wss cC cc vx cv ccnv cdv co cdm wss w3a vx wex vx cA wph vx nfv
      wps cB cc vx cv cdv co cdm wss cC cc vx cv ccnv cdv co cdm wss w3a vx
      nfe1 wph vx cv cA wcel wps wch wa wps cB cc vx cv cdv co cdm wss cC cc
      vx cv ccnv cdv co cdm wss w3a vx wex wi wph vx cv cA wcel wa wps wch wa
      wps cB cc vx cv cdv co cdm wss cC cc vx cv ccnv cdv co cdm wss w3a vx
      wex wph vx cv cA wcel wa wps wch wa wa wps cB cc vx cv cdv co cdm wss cC
      cc vx cv ccnv cdv co cdm wss w3a wps cB cc vx cv cdv co cdm wss cC cc vx
      cv ccnv cdv co cdm wss w3a vx wex wph vx cv cA wcel wa wps wch wa wa wps
      cB cc vx cv cdv co cdm wss cC cc vx cv ccnv cdv co cdm wss wph vx cv cA
      wcel wa wps wch simprl wph vx cv cA wcel wa wps wch wa wa cB cC cA vx cv
      vy vz rmgd028.2 rmgd028.3 rmgd028.4 rmgd028.5 rmcandhol wph vx cv cA
      wcel wa wps wch wa wa cB cC cA vx cv vy vz rmgd028.2 rmgd028.3 rmgd028.4
      rmgd028.5 rmgd028.6 rmgd028.7 rmpairinv 3jca wps cB cc vx cv cdv co cdm
      wss cC cc vx cv ccnv cdv co cdm wss w3a vx 19.8a syl ex ex rexlimd mpd
      $.
$}



${
  $d l A $.
  $d l f $.
  $d d A $.
  $d d f $.
  $d l d $.
  $d f ph $.
  $d f A $.
  rmfinish.def $e |- C = { d e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( (
    d ` 0 ) = 0 /\ A C_ dom ( CC _D d ) /\ E. l e. ( ( 0 ( ball ` ( abs o. - )
    ) 1 ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I |` A ) ) ) } $.
  rmfinish.op $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmfinish.max $e |- ( ph -> E. f e. C ( f : A -1-1-onto-> ( 0 ( ball ` ( abs
    o. - ) ) 1 ) /\ 0 < ( M ` f ) ) ) $.
  $( Close the biholomorphic conclusion from an onto candidate. The inverse
    derivative comes from the stored global left inverse. $)
  rmfinish $p |- ( ph -> E. f ( f : A -1-1-onto-> ( 0 ( ball ` ( abs o. - ) )
    1 ) /\ A C_ dom ( CC _D f ) /\ ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC
    _D `' f ) ) ) $=
    wph cA cc0 c1 cabs cmin ccom cbl cfv co vf cv wf1o cc0 vf cv cM cfv clt
      wbr vf vd vl cC cA cc0 c1 cabs cmin ccom cbl cfv co rmfinish.max
      rmfinish.def wph cA cc0 c1 cabs cmin ccom cbl cfv co vf cv wf1o cc0 vf
      cv cM cfv clt wbr wa cA ccnfld ctopn cfv wcel vf cC rmfinish.op
      rmjointcut046 wph vf cv cC wcel wa cA cc0 c1 cabs cmin ccom cbl cfv co
      vf cv wf1o cc0 vf cv cM cfv clt wbr wa wa rmts206 wph vf cv cC wcel cA
      cc0 c1 cabs cmin ccom cbl cfv co vf cv wf1o cc0 vf cv cM cfv clt wbr wa
      simplr cc0 c1 cabs cmin ccom cbl cfv co cc wss wph vf cv cC wcel wa cA
      cc0 c1 cabs cmin ccom cbl cfv co vf cv wf1o cc0 vf cv cM cfv clt wbr wa
      wa rmdkbss a1i wph vf cv cC wcel wa cA cc0 c1 cabs cmin ccom cbl cfv co
      vf cv wf1o cc0 vf cv cM cfv clt wbr simprl rmgd028 $.
$}
${
  rmgd061.1 $e |- D = B $.
  $( Shared derivation using exbii, 3anbi123i, ax-mp, eqcomi, f1oeq3. $)
  rmgd061 $p |- ( E. x ( x : A -1-1-onto-> B /\ ph /\ B C_ C ) <-> E. x ( x :
    A -1-1-onto-> D /\ ph /\ D C_ C ) ) $=
    cA cB vx cv wf1o wph cB cC wss w3a cA cD vx cv wf1o wph cD cC wss w3a vx
      cA cB vx cv wf1o cA cD vx cv wf1o wph wph cB cC wss cD cC wss cB cD wceq
      cA cB vx cv wf1o cA cD vx cv wf1o wb cD cB rmgd061.1 eqcomi cB cD cA vx
      cv f1oeq3 ax-mp wph biid cB cD cC cD cB rmgd061.1 eqcomi sseq1i
      3anbi123i exbii $.
$}


${
  $d f z $.
  $( Both presentations of the target disk give equivalent existential
    statements. $)
  rmout $p |- ( E. f ( f : A -1-1-onto-> ( 0 ( ball ` ( abs o. - ) ) 1 ) /\ A
    C_ dom ( CC _D f ) /\ ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D `' f
    ) ) <-> E. f ( f : A -1-1-onto-> { z e. CC | ( abs ` z ) < 1 } /\ A C_ dom
    ( CC _D f ) /\ { z e. CC | ( abs ` z ) < 1 } C_ dom ( CC _D `' f ) ) ) $=
    cA cc vf cv cdv co cdm wss vf cA cc0 c1 cabs cmin ccom cbl cfv co cc vf cv
      ccnv cdv co cdm vz cv cabs cfv c1 clt wbr vz cc crab vz rmdkeq rmgd061 $.
$}

${
  $d l A $.
  $d l f $.
  $d l g $.
  $d l y $.
  $d d A $.
  $d d f $.
  $d d g $.
  $d d y $.
  $d l d $.
  $d f ph $.
  $d f C $.
  $d f M $.
  $d f A $.
  $d f X $.
  $d f z $.
  $d y ph $.
  $d y C $.
  $d y M $.
  $d y A $.
  $d y X $.
  $d y z $.
  $d g ph $.
  $d g C $.
  $d g M $.
  $d g A $.
  $d g X $.
  $d g z $.
  $d f y g $.
  $d h C $.
  $d h X $.
  $d h f $.
  $d h g $.
  $d h A $.
  $d h z $.
  $d h ph $.
  $d z A $.
  $d z X $.
  rmmax.def $e |- C = { d e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( ( d
    ` 0 ) = 0 /\ A C_ dom ( CC _D d ) /\ E. l e. ( ( 0 ( ball ` ( abs o. - ) )
    1 ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I |` A ) ) ) } $.
  rmmax.read $e |- M = ( h e. C |-> ( abs ` ( h ` X ) ) ) $.
  rmmax.op $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmmax.sc $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmmax.ss $e |- ( ph -> A C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmmax.z $e |- ( ph -> 0 e. A ) $.
  rmmax.x $e |- ( ph -> X e. A ) $.
  rmmax.nx $e |- ( ph -> X =/= 0 ) $.
  rmmax.cov $e |- ( ph -> ( z e. ( CC \ { 0 } ) |-> ( z ^ 2 ) ) e. ( ( (
    TopOpen ` CCfld ) |`t ( CC \ { 0 } ) ) CovMap ( ( TopOpen ` CCfld ) |`t (
    CC \ { 0 } ) ) ) ) $.
  rmmax.cl $e |- ( ph -> ran M e. ( Clsd ` ( topGen ` ran (,) ) ) ) $.
  $( The paired extremal argument. A nonzero second point and closed scalar
    image force surjectivity. The identity seed and each improvement are
    constructed here. $)
  rmmax $p |- ( ph -> E. f e. C ( f : A -1-1-onto-> ( 0 ( ball ` ( abs o. - )
    ) 1 ) /\ 0 < ( M ` f ) ) ) $=
    wph vy vz cA cc0 c1 cabs cmin ccom cbl cfv co cC vf vg vh cid cA cres cM
      cX vz cv cabs cfv c1 clt wbr vz cc crab cc0 c1 cabs cmin ccom cbl cfv co
      vz rmdkeq eqcomi rmmax.read rmmax.cl wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cC vd vl rmmax.def rmmax.op wph rmts206 rmmax.ss rmmax.z rmseed
      wph cX cid cA cres cfv cX cc0 wph cX cA wcel cX cid cA cres cfv cX wceq
      rmmax.x cA cX fvresi syl rmmax.nx eqnetrd wph cX vg cv cfv cc0 c1 cabs
      cmin ccom cbl cfv co wcel vg cC wph vg cv cC wcel wa cA cc0 c1 cabs cmin
      ccom cbl cfv co cX vg cv wph vg cv cC wcel wa cA cc0 c1 cabs cmin ccom
      cbl cfv co cC vg cv vd vl rmmax.def wph cA ccnfld ctopn cfv wcel vg cv
      cC wcel rmmax.op adantr wph vg cv cC wcel wa rmts206 wph vg cv cC wcel
      simpr rmcandf wph cX cA wcel vg cv cC wcel rmmax.x adantr ffvelcdmd
      ralrimiva wph vf cv cC wcel wa cc0 vf cv cM cfv clt wbr wa cA cc0 c1
      cabs cmin ccom cbl cfv co cC vf cv vd vl rmmax.def wph cc0 vf cv cM cfv
      clt wbr cA ccnfld ctopn cfv wcel vf cC rmmax.op rmjointcut046 wph vf cv
      cC wcel wa cc0 vf cv cM cfv clt wbr wa rmts206 wph vf cv cC wcel cc0 vf
      cv cM cfv clt wbr simplr cc0 c1 cabs cmin ccom cbl cfv co cc wss wph vf
      cv cC wcel wa cc0 vf cv cM cfv clt wbr wa rmdkbss a1i rmpairinj wph vf
      cv cC wcel wa cc0 vf cv cM cfv clt wbr wa cA cc0 c1 cabs cmin ccom cbl
      cfv co cC vf cv vd vl rmmax.def wph cc0 vf cv cM cfv clt wbr cA ccnfld
      ctopn cfv wcel vf cC rmmax.op rmjointcut046 wph vf cv cC wcel wa cc0 vf
      cv cM cfv clt wbr wa rmts206 wph vf cv cC wcel cc0 vf cv cM cfv clt wbr
      simplr wph cc0 vf cv cM cfv clt wbr cc0 cA wcel vf cC rmmax.z
      rmjointcut046 rmpairz wph vf cv cC wcel wa cc0 vf cv cM cfv clt wbr wa
      vy cv cc0 c1 cabs cmin ccom cbl cfv co vf cv crn cdif wcel wa vz cA cC
      vg vf cv cX vy cv vd vl rmmax.def wph vf cv cC wcel wa cc0 vf cv cM cfv
      clt wbr wa cA ccnfld ctopn cfv wcel vy cv cc0 c1 cabs cmin ccom cbl cfv
      co vf cv crn cdif wcel wph cc0 vf cv cM cfv clt wbr cA ccnfld ctopn cfv
      wcel vf cC rmmax.op rmjointcut046 adantr wph vf cv cC wcel wa cc0 vf cv
      cM cfv clt wbr wa ccnfld ctopn cfv cA crest co csconn wcel vy cv cc0 c1
      cabs cmin ccom cbl cfv co vf cv crn cdif wcel wph cc0 vf cv cM cfv clt
      wbr ccnfld ctopn cfv cA crest co csconn wcel vf cC rmmax.sc
      rmjointcut046 adantr wph vf cv cC wcel wa cc0 vf cv cM cfv clt wbr wa
      cc0 cA wcel vy cv cc0 c1 cabs cmin ccom cbl cfv co vf cv crn cdif wcel
      wph cc0 vf cv cM cfv clt wbr cc0 cA wcel vf cC rmmax.z rmjointcut046
      adantr wph vf cv cC wcel wa cc0 vf cv cM cfv clt wbr wa cX cA wcel vy cv
      cc0 c1 cabs cmin ccom cbl cfv co vf cv crn cdif wcel wph cc0 vf cv cM
      cfv clt wbr cX cA wcel vf cC rmmax.x rmjointcut046 adantr wph vf cv cC
      wcel wa cc0 vf cv cM cfv clt wbr wa vz cc cc0 csn cdif vz cv c2 cexp co
      cmpt ccnfld ctopn cfv cc cc0 csn cdif crest co ccnfld ctopn cfv cc cc0
      csn cdif crest co ccvm co wcel vy cv cc0 c1 cabs cmin ccom cbl cfv co vf
      cv crn cdif wcel wph cc0 vf cv cM cfv clt wbr vz cc cc0 csn cdif vz cv
      c2 cexp co cmpt ccnfld ctopn cfv cc cc0 csn cdif crest co ccnfld ctopn
      cfv cc cc0 csn cdif crest co ccvm co wcel vf cC rmmax.cov rmjointcut046
      adantr wph vf cv cC wcel wa cc0 vf cv cM cfv clt wbr wa vf cv cC wcel vy
      cv cc0 c1 cabs cmin ccom cbl cfv co vf cv crn cdif wcel wph vf cv cC
      wcel cc0 vf cv cM cfv clt wbr simplr adantr wph vf cv cC wcel wa cc0 vf
      cv cM cfv clt wbr wa vy cv cc0 c1 cabs cmin ccom cbl cfv co vf cv crn
      cdif wcel simpr rmcorrect rmex2cl $.
  $( The extremal proof gives a biholomorphism, including complex
    differentiability of the inverse on the whole disk. $)
  rmmaxbh $p |- ( ph -> E. f ( f : A -1-1-onto-> { z e. CC | ( abs ` z ) < 1 }
    /\ A C_ dom ( CC _D f ) /\ { z e. CC | ( abs ` z ) < 1 } C_ dom ( CC _D `'
    f ) ) ) $=
    wph cA cc0 c1 cabs cmin ccom cbl cfv co vf cv wf1o cA cc vf cv cdv co cdm
      wss cc0 c1 cabs cmin ccom cbl cfv co cc vf cv ccnv cdv co cdm wss w3a vf
      wex cA vz cv cabs cfv c1 clt wbr vz cc crab vf cv wf1o cA cc vf cv cdv
      co cdm wss vz cv cabs cfv c1 clt wbr vz cc crab cc vf cv ccnv cdv co cdm
      wss w3a vf wex wph cA cC vf cM vd vl rmmax.def rmmax.op wph vz cA cC vf
      vh cM cX vd vl rmmax.def rmmax.read rmmax.op rmmax.sc rmmax.ss rmmax.z
      rmmax.x rmmax.nx rmmax.cov rmmax.cl rmmax rmfinish vz cA vf rmout sylib
      $.
$}
