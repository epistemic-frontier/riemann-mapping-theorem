  $( The punctured unit disk is open. $)
  rmmbpop $p |- ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) e. ( TopOpen `
    CCfld ) $=
    cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel cc0 csn ccnfld
      ctopn cfv ccld cfv wcel cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      ccnfld ctopn cfv wcel rmdkbop ccnfld ctopn cfv ct1 wcel cc0 cc wcel cc0
      csn ccnfld ctopn cfv ccld cfv wcel ccnfld ctopn cfv cha wcel ccnfld
      ctopn cfv ct1 wcel ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldhaus
      ccnfld ctopn cfv haust1 ax-mp 0cn cc0 ccnfld ctopn cfv cc unicntop
      t1sncld mp2an cc0 c1 cabs cmin ccom cbl cfv co cc0 csn ccnfld ctopn cfv
      cc unicntop difopn mp2an $.
  $( The punctured disk is contained in the punctured plane. $)
  rmmbpss $p |- ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) C_ ( CC \ { 0 } )
    $=
    cc0 c1 cabs cmin ccom cbl cfv co cc wss cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cc cc0 csn cdif wss rmdkbss cc0 c1 cabs cmin ccom cbl cfv
      co cc cc0 csn ssdif ax-mp $.
${
  rmmbp.1 $e |- ( ph -> F : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> CC ) $.
  rmmbp.2 $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D F ) )
    $.
  $( The central function value is complex. $)
  rmmbpf0 $p |- ( ph -> ( F ` 0 ) e. CC ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc cc0 cF rmmbp.1 cc0 cc0 c1 cabs
      cmin ccom cbl cfv co wcel wph rmdkb0 a1i ffvelcdmd $.
  $( The central derivative is complex. $)
  rmmbpdf0 $p |- ( ph -> ( ( CC _D F ) ` 0 ) e. CC ) $=
    wph cc cF cdv co cdm cc cc0 cc cF cdv co cc cF cdv co cdm cc cc cF cdv co
      wf wph cF dvfcn a1i wph cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co
      cdm cc0 rmmbp.2 cc0 cc0 c1 cabs cmin ccom cbl cfv co wcel wph rmdkb0 a1i
      sseldd ffvelcdmd $.
$}

${
  rmmbpv.1 $e |- ( ph -> F : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> CC ) $.
  rmmbpv.2 $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D F ) )
    $.
  rmmbpv.3 $e |- ( ph -> Z e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) ) $.
  $( The difference of values divided by the squared argument is defined on
    the punctured unit disk. $)
  rmmbgcl $p |- ( ph -> ( ( ( F ` Z ) - ( F ` 0 ) ) / ( Z ^ 2 ) ) e. CC ) $=
    wph cZ cF cfv cc0 cF cfv cmin co cZ c2 cexp co wph cZ cF cfv cc0 cF cfv
      wph cc0 c1 cabs cmin ccom cbl cfv co cc cZ cF rmmbpv.1 wph cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif cc0 c1 cabs cmin ccom cbl cfv co cZ
      wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn difssd rmmbpv.3 sseldd
      ffvelcdmd wph cF rmmbpv.1 rmmbpv.2 rmmbpf0 subcld wph cZ wph cZ cc wcel
      cZ cc0 wne wph cZ cc cc0 csn cdif wcel cZ cc wcel cZ cc0 wne wa wph cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif cZ cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif wss wph rmmbpss a1i
      rmmbpv.3 sseldd cZ cc cc0 eldifsn sylib simpld sqcld wph cZ c2 cexp co
      cc0 wne cZ cc0 wne wph cZ cc wcel cZ cc0 wne wph cZ cc cc0 csn cdif wcel
      cZ cc wcel cZ cc0 wne wa wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif cc cc0 csn cdif cZ cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc
      cc0 csn cdif wss wph rmmbpss a1i rmmbpv.3 sseldd cZ cc cc0 eldifsn sylib
      simprd wph cZ cc wcel cZ c2 cexp co cc0 wne cZ cc0 wne wb wph cZ cc wcel
      cZ cc0 wne wph cZ cc cc0 csn cdif wcel cZ cc wcel cZ cc0 wne wa wph cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif cZ cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif wss wph rmmbpss a1i
      rmmbpv.3 sseldd cZ cc cc0 eldifsn sylib simpld cZ sqne0 syl mpbird
      divcld $.
  $( The Cauchy remainder has complex values on the punctured disk. $)
  rmmbwcl $p |- ( ph -> ( ( ( ( F ` Z ) - ( F ` 0 ) ) / ( Z ^ 2 ) ) - ( ( ( CC
    _D F ) ` 0 ) x. ( 1 / Z ) ) ) e. CC ) $=
    wph cZ cF cfv cc0 cF cfv cmin co cZ c2 cexp co cdiv co cc0 cc cF cdv co
      cfv c1 cZ cdiv co cmul co wph cF cZ rmmbpv.1 rmmbpv.2 rmmbpv.3 rmmbgcl
      wph cc0 cc cF cdv co cfv c1 cZ cdiv co wph cF rmmbpv.1 rmmbpv.2 rmmbpdf0
      wph c1 cZ wph 1cnd wph cZ cc wcel cZ cc0 wne wph cZ cc cc0 csn cdif wcel
      cZ cc wcel cZ cc0 wne wa wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif cc cc0 csn cdif cZ cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc
      cc0 csn cdif wss wph rmmbpss a1i rmmbpv.3 sseldd cZ cc cc0 eldifsn sylib
      simpld wph cZ cc wcel cZ cc0 wne wph cZ cc cc0 csn cdif wcel cZ cc wcel
      cZ cc0 wne wa wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0
      csn cdif cZ cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn
      cdif wss wph rmmbpss a1i rmmbpv.3 sseldd cZ cc cc0 eldifsn sylib simprd
      divcld mulcld subcld $.
$}

${
  $d x F $.
  rmmbpw.1 $e |- ( ph -> F : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> CC ) $.
  rmmbpw.2 $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D F ) )
    $.
  $( The indicated quotient is a complex-valued function. $)
  rmmbgf $p |- ( ph -> ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |->
    ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) ) : ( ( 0 ( ball ` ( abs o. - )
    ) 1 ) \ { 0 } ) --> CC ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl
      cfv co cc cF cdv co cdm wss cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif cc vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv
      cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cmpt wf rmmbpw.1 rmmbpw.2
      cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv
      co cc cF cdv co cdm wss wa vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc cc0 c1
      cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc
      cF cdv co cdm wss wa vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      wcel wa cF vx cv cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs
      cmin ccom cbl cfv co cc cF cdv co cdm wss vx cv cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wcel simpll cc0 c1 cabs cmin ccom cbl cfv co cc
      cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss vx cv cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif wcel simplr cc0 c1 cabs cmin ccom
      cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm
      wss wa vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel simpr
      rmmbgcl fmpttd syl2anc $.
  $( The indicated quotient is a complex-valued function. $)
  rmmbwf $p |- ( ph -> ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |->
    ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x. ( 1
    / x ) ) ) ) : ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) --> CC ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl
      cfv co cc cF cdv co cdm wss cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif cc vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv
      cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx
      cv cdiv co cmul co cmin co cmpt wf rmmbpw.1 rmmbpw.2 cc0 c1 cabs cmin
      ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co
      cdm wss wa vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv
      cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx
      cv cdiv co cmul co cmin co cc cc0 c1 cabs cmin ccom cbl cfv co cc cF wf
      cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss wa vx cv cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa cF vx cv cc0 c1 cabs cmin
      ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co
      cdm wss vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel simpll
      cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv
      co cc cF cdv co cdm wss vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif wcel simplr cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs
      cmin ccom cbl cfv co cc cF cdv co cdm wss wa vx cv cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wcel simpr rmmbwcl fmpttd syl2anc $.
$}

${
  $d x F $.
  $d x Z $.
  rmmbpwv.1 $e |- ( ph -> F : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> CC ) $.
  rmmbpwv.2 $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D F ) )
    $.
  rmmbpwv.3 $e |- ( ph -> Z e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) )
    $.
  $( Evaluate the indicated function at any point of the punctured disk. $)
  rmmbgv $p |- ( ph -> ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    |-> ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) ) ` Z ) = ( ( ( F ` Z ) - (
    F ` 0 ) ) / ( Z ^ 2 ) ) ) $=
    wph vx cZ vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cZ cF
      cfv cc0 cF cfv cmin co cZ c2 cexp co cdiv co cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx
      cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cmpt cc vx cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co
      vx cv c2 cexp co cdiv co cmpt eqid vx cv cZ wceq vx cv cF cfv cc0 cF cfv
      cmin co cZ cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cZ c2 cexp co cdiv
      vx cv cZ wceq vx cv cF cfv cZ cF cfv cc0 cF cfv cmin vx cv cZ cF fveq2
      oveq1d vx cv cZ c2 cexp oveq1 oveq12d rmmbpwv.3 wph cF cZ rmmbpwv.1
      rmmbpwv.2 rmmbpwv.3 rmmbgcl fvmptd3 $.
  $( Evaluate the indicated function at any point of the punctured disk. $)
  rmmbwv $p |- ( ph -> ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x.
    ( 1 / x ) ) ) ) ` Z ) = ( ( ( ( F ` Z ) - ( F ` 0 ) ) / ( Z ^ 2 ) ) - ( (
    ( CC _D F ) ` 0 ) x. ( 1 / Z ) ) ) ) $=
    wph vx cZ vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc
      cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cZ cF cfv cc0 cF cfv cmin
      co cZ c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 cZ cdiv co cmul co cmin
      co cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2
      cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co
      cmpt cc vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv
      cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx
      cv cdiv co cmul co cmin co cmpt eqid vx cv cZ wceq vx cv cF cfv cc0 cF
      cfv cmin co vx cv c2 cexp co cdiv co cZ cF cfv cc0 cF cfv cmin co cZ c2
      cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cc0 cc cF
      cdv co cfv c1 cZ cdiv co cmul co cmin vx cv cZ wceq vx cv cF cfv cc0 cF
      cfv cmin co cZ cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cZ c2 cexp co
      cdiv vx cv cZ wceq vx cv cF cfv cZ cF cfv cc0 cF cfv cmin vx cv cZ cF
      fveq2 oveq1d vx cv cZ c2 cexp oveq1 oveq12d vx cv cZ wceq c1 vx cv cdiv
      co c1 cZ cdiv co cc0 cc cF cdv co cfv cmul vx cv cZ c1 cdiv oveq2 oveq2d
      oveq12d rmmbpwv.3 wph cF cZ rmmbpwv.1 rmmbpwv.2 rmmbpwv.3 rmmbwcl
      fvmptd3 $.
$}

${
  $d x F $.
  rmmbpfd.1 $e |- ( ph -> F : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> CC ) $.
  rmmbpfd.2 $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D F ) )
    $.
  $( Restrict the derivative of the original function to the punctured disk.
    $)
  rmmbpfd $p |- ( ph -> ( CC _D ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0
    } ) |-> ( F ` x ) ) ) = ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    |-> ( ( CC _D F ) ` x ) ) ) $=
    wph cc cF cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cres cdv co cc cF
      cdv co cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cres cc vx cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cmpt cdv co vx cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cc cF cdv co cfv cmpt
      wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cF cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel
      wph rmdkbop a1i cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif ccnfld
      ctopn cfv wcel wph rmmbpop a1i rmmbpfd.1 rmmbud wph cF cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif cres vx cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif vx cv cF cfv cmpt cc cdv wph vx cc0 c1 cabs cmin ccom cbl
      cfv co cc cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cF rmmbpfd.1 wph
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn difssd feqresmpt oveq2d wph vx
      cc cF cdv co cdm cc cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cF
      cdv co cc cF cdv co cdm cc cc cF cdv co wf wph cF dvfcn a1i wph cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif cc0 c1 cabs cmin ccom cbl cfv co
      cc cF cdv co cdm wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn difssd
      rmmbpfd.2 sstrd feqresmpt 3eqtr3d $.
$}

${
  $d x ph $.
  $d x F $.
  rmmbpg.1 $e |- ( ph -> F : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> CC ) $.
  rmmbpg.2 $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D F ) )
    $.
  $( The derivative of the first quotient follows from the quotient rule. $)
  rmmbgdv $p |- ( ph -> ( CC _D ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0
    } ) |-> ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) ) ) = ( x e. ( ( 0 (
    ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( ( ( CC _D F ) ` x ) - 0 )
    x. ( x ^ 2 ) ) - ( ( ( 1 x. x ) + ( 1 x. x ) ) x. ( ( F ` x ) - ( F ` 0 )
    ) ) ) / ( ( x ^ 2 ) ^ 2 ) ) ) ) $=
    wph vx vx cv cF cfv cc0 cF cfv cmin co vx cv cc cF cdv co cfv cc0 cmin co
      vx cv c2 cexp co c1 vx cv cmul co c1 vx cv cmul co caddc co cc cc cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif cc cr cc cpr wcel wph cnelprrecn
      a1i wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx
      cv cF cfv cc0 cF cfv wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif wcel wa cc0 c1 cabs cmin ccom cbl cfv co cc vx cv cF wph cc0 c1
      cabs cmin ccom cbl cfv co cc cF wf vx cv cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif wcel rmmbpg.1 adantr wph cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif cc0 c1 cabs cmin ccom cbl cfv co vx cv wph cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn difssd sselda ffvelcdmd wph cc0 cF cfv cc
      wcel vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wph cF
      rmmbpg.1 rmmbpg.2 rmmbpf0 adantr subcld wph vx cv cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wcel wa vx cv cc cF cdv co cfv cc0 wph vx cv cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa cc cF cdv co cdm cc vx
      cv cc cF cdv co cc cF cdv co cdm cc cc cF cdv co wf wph vx cv cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa cF dvfcn a1i wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa cc0 c1 cabs cmin
      ccom cbl cfv co cc cF cdv co cdm vx cv wph cc0 c1 cabs cmin ccom cbl cfv
      co cc cF cdv co cdm wss vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif wcel rmmbpg.2 adantr wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif cc0 c1 cabs cmin ccom cbl cfv co vx cv wph cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn difssd sselda sseldd ffvelcdmd wph vx cv cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif wcel wa 0cnd subcld wph vx vx cv cF
      cfv vx cv cc cF cdv co cfv cc0 cF cfv cc0 cc cc cc cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif cc cr cc cpr wcel wph cnelprrecn a1i wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa cc0 c1 cabs cmin
      ccom cbl cfv co cc vx cv cF wph cc0 c1 cabs cmin ccom cbl cfv co cc cF
      wf vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel rmmbpg.1
      adantr wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc0 c1 cabs
      cmin ccom cbl cfv co vx cv wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      difssd sselda ffvelcdmd wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif wcel wa cc cF cdv co cdm cc vx cv cc cF cdv co cc cF cdv co cdm
      cc cc cF cdv co wf wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif wcel wa cF dvfcn a1i wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif wcel wa cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm vx cv
      wph cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss vx cv cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif wcel rmmbpg.2 adantr wph cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif cc0 c1 cabs cmin ccom cbl cfv co
      vx cv wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn difssd sselda sseldd
      ffvelcdmd wph vx cF rmmbpg.1 rmmbpg.2 rmmbpfd wph cc0 cF cfv cc wcel vx
      cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wph cF rmmbpg.1
      rmmbpg.2 rmmbpf0 adantr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif wcel wa 0cnd wph vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif cc0 cF cfv cc cc cr cc cpr wcel wph cnelprrecn a1i wph cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif ccnfld ctopn cfv ccnfld ctopn cfv cc
      crest co cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif ccnfld ctopn cfv
      wcel wph rmmbpop a1i ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc
      crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid
      cnfldtop ccnfld ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi wph cF
      rmmbpg.1 rmmbpg.2 rmmbpf0 dvmptconst dvmptsub wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif wcel wa vx cv c2 cexp co cc cc0 wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx cv wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx cv cc wcel vx
      cv cc0 wne wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel
      wa vx cv cc cc0 csn cdif wcel vx cv cc wcel vx cv cc0 wne wa wph cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif vx cv cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif wss wph rmmbpss a1i
      sselda vx cv cc cc0 eldifsn sylib simpld sqcld wph vx cv cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif wcel wa vx cv c2 cexp co cc0 wne vx cv
      cc0 wne wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa
      vx cv cc wcel vx cv cc0 wne wph vx cv cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif wcel wa vx cv cc cc0 csn cdif wcel vx cv cc wcel vx cv cc0
      wne wa wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif
      vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif wss
      wph rmmbpss a1i sselda vx cv cc cc0 eldifsn sylib simprd wph vx cv cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx cv cc wcel vx cv c2
      cexp co cc0 wne vx cv cc0 wne wb wph vx cv cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif wcel wa vx cv cc wcel vx cv cc0 wne wph vx cv cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx cv cc cc0 csn cdif
      wcel vx cv cc wcel vx cv cc0 wne wa wph cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cc cc0 csn cdif vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif cc cc0 csn cdif wss wph rmmbpss a1i sselda vx cv cc cc0 eldifsn
      sylib simpld vx cv sqne0 syl mpbird eldifsnd wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif wcel wa c1 vx cv cmul co c1 vx cv cmul co
      wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa c1 vx cv
      wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa 1cnd wph
      vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx cv cc
      wcel vx cv cc0 wne wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif wcel wa vx cv cc cc0 csn cdif wcel vx cv cc wcel vx cv cc0 wne wa
      wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif vx cv
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif wss wph
      rmmbpss a1i sselda vx cv cc cc0 eldifsn sylib simpld mulcld wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa c1 vx cv wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa 1cnd wph vx cv cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx cv cc wcel vx cv
      cc0 wne wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa
      vx cv cc cc0 csn cdif wcel vx cv cc wcel vx cv cc0 wne wa wph cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif vx cv cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif wss wph rmmbpss a1i
      sselda vx cv cc cc0 eldifsn sylib simpld mulcld addcld wph cc vx cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif vx cv c2 cexp co cmpt cdv co cc
      vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv vx cv cmul co
      cmpt cdv co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif c1 vx cv
      cmul co c1 vx cv cmul co caddc co cmpt wph vx cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif vx cv c2 cexp co cmpt vx cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif vx cv vx cv cmul co cmpt cc cdv wph vx cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif vx cv c2 cexp co vx cv vx cv cmul co
      wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx cv
      wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx cv cc
      wcel vx cv cc0 wne wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif wcel wa vx cv cc cc0 csn cdif wcel vx cv cc wcel vx cv cc0 wne wa
      wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif vx cv
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif wss wph
      rmmbpss a1i sselda vx cv cc cc0 eldifsn sylib simpld sqvald mpteq2dva
      oveq2d wph vx vx cv c1 vx cv c1 cc cc cc cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif cc cr cc cpr wcel wph cnelprrecn a1i wph vx cv cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx cv cc wcel vx cv cc0
      wne wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx
      cv cc cc0 csn cdif wcel vx cv cc wcel vx cv cc0 wne wa wph cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif vx cv cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif wss wph rmmbpss a1i sselda
      vx cv cc cc0 eldifsn sylib simpld wph vx cv cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif wcel wa 1cnd wph vx cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cc cc cr cc cpr wcel wph cnelprrecn a1i wph cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif ccnfld ctopn cfv ccnfld ctopn cfv cc
      crest co cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif ccnfld ctopn cfv
      wcel wph rmmbpop a1i ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc
      crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid
      cnfldtop ccnfld ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi
      dvmptidg wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa
      vx cv cc wcel vx cv cc0 wne wph vx cv cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif wcel wa vx cv cc cc0 csn cdif wcel vx cv cc wcel vx cv cc0
      wne wa wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif
      vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif wss
      wph rmmbpss a1i sselda vx cv cc cc0 eldifsn sylib simpld wph vx cv cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa 1cnd wph vx cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif cc cc cr cc cpr wcel wph
      cnelprrecn a1i wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif ccnfld
      ctopn cfv ccnfld ctopn cfv cc crest co cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif ccnfld ctopn cfv wcel wph rmmbpop a1i ccnfld ctopn cfv ctop
      wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid
      ax-mp eleqtrrdi dvmptidg dvmptmul eqtrd dvmptdiv $.
  $( Differentiate the Cauchy remainder off the center. $)
  rmmbwdv $p |- ( ph -> ( CC _D ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0
    } ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0
    ) x. ( 1 / x ) ) ) ) ) = ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 }
    ) |-> ( ( ( ( ( ( ( CC _D F ) ` x ) - 0 ) x. ( x ^ 2 ) ) - ( ( ( 1 x. x )
    + ( 1 x. x ) ) x. ( ( F ` x ) - ( F ` 0 ) ) ) ) / ( ( x ^ 2 ) ^ 2 ) ) - (
    ( ( CC _D F ) ` 0 ) x. ( ( ( 0 x. x ) - ( 1 x. 1 ) ) / ( x ^ 2 ) ) ) ) ) )
    $=
    wph vx vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co vx cv cc
      cF cdv co cfv cc0 cmin co vx cv c2 cexp co cmul co c1 vx cv cmul co c1
      vx cv cmul co caddc co vx cv cF cfv cc0 cF cfv cmin co cmul co cmin co
      vx cv c2 cexp co c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv
      co cmul co cc0 cc cF cdv co cfv cc0 vx cv cmul co c1 c1 cmul co cmin co
      vx cv c2 cexp co cdiv co cmul co cc cvv cvv cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif cc cr cc cpr wcel wph cnelprrecn a1i wph vx cv cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa cF vx cv wph cc0 c1
      cabs cmin ccom cbl cfv co cc cF wf vx cv cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif wcel rmmbpg.1 adantr wph cc0 c1 cabs cmin ccom cbl cfv
      co cc cF cdv co cdm wss vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif wcel rmmbpg.2 adantr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif wcel simpr rmmbgcl vx cv cc cF cdv co cfv cc0 cmin co vx cv c2
      cexp co cmul co c1 vx cv cmul co c1 vx cv cmul co caddc co vx cv cF cfv
      cc0 cF cfv cmin co cmul co cmin co vx cv c2 cexp co c2 cexp co cdiv co
      cvv wcel wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa
      vx cv cc cF cdv co cfv cc0 cmin co vx cv c2 cexp co cmul co c1 vx cv
      cmul co c1 vx cv cmul co caddc co vx cv cF cfv cc0 cF cfv cmin co cmul
      co cmin co vx cv c2 cexp co c2 cexp co cdiv ovex a1i wph vx cF rmmbpg.1
      rmmbpg.2 rmmbgdv wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      wcel wa cc0 cc cF cdv co cfv c1 vx cv cdiv co wph cc0 cc cF cdv co cfv
      cc wcel vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wph cF
      rmmbpg.1 rmmbpg.2 rmmbpdf0 adantr wph vx cv cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif wcel wa c1 vx cv wph vx cv cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif wcel wa 1cnd wph vx cv cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif wcel wa vx cv cc wcel vx cv cc0 wne wph vx cv cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx cv cc cc0 csn cdif
      wcel vx cv cc wcel vx cv cc0 wne wa wph cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cc cc0 csn cdif vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif cc cc0 csn cdif wss wph rmmbpss a1i sselda vx cv cc cc0 eldifsn
      sylib simpld wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      wcel wa vx cv cc wcel vx cv cc0 wne wph vx cv cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif wcel wa vx cv cc cc0 csn cdif wcel vx cv cc wcel vx
      cv cc0 wne wa wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0
      csn cdif vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn
      cdif wss wph rmmbpss a1i sselda vx cv cc cc0 eldifsn sylib simprd divcld
      mulcld cc0 cc cF cdv co cfv cc0 vx cv cmul co c1 c1 cmul co cmin co vx
      cv c2 cexp co cdiv co cmul co cvv wcel wph vx cv cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wcel wa cc0 cc cF cdv co cfv cc0 vx cv cmul co
      c1 c1 cmul co cmin co vx cv c2 cexp co cdiv co cmul ovex a1i wph vx c1
      vx cv cdiv co cc0 vx cv cmul co c1 c1 cmul co cmin co vx cv c2 cexp co
      cdiv co cc0 cc cF cdv co cfv cc cvv cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif cc cr cc cpr wcel wph cnelprrecn a1i wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif wcel wa c1 vx cv wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif wcel wa 1cnd wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif wcel wa vx cv cc wcel vx cv cc0 wne wph vx
      cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx cv cc cc0
      csn cdif wcel vx cv cc wcel vx cv cc0 wne wa wph cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif cc cc0 csn cdif vx cv cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif cc cc0 csn cdif wss wph rmmbpss a1i sselda vx cv cc
      cc0 eldifsn sylib simpld wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif wcel wa vx cv cc wcel vx cv cc0 wne wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif wcel wa vx cv cc cc0 csn cdif wcel vx cv cc
      wcel vx cv cc0 wne wa wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      cc cc0 csn cdif vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc
      cc0 csn cdif wss wph rmmbpss a1i sselda vx cv cc cc0 eldifsn sylib
      simprd divcld cc0 vx cv cmul co c1 c1 cmul co cmin co vx cv c2 cexp co
      cdiv co cvv wcel wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      wcel wa cc0 vx cv cmul co c1 c1 cmul co cmin co vx cv c2 cexp co cdiv
      ovex a1i wph vx c1 cc0 vx cv c1 cc cc cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cc cr cc cpr wcel wph cnelprrecn a1i wph vx cv cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif wcel wa 1cnd wph vx cv cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif wcel wa 0cnd wph vx cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif c1 cc cc cr cc cpr wcel wph cnelprrecn a1i
      wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif ccnfld ctopn cfv
      ccnfld ctopn cfv cc crest co cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif ccnfld ctopn cfv wcel wph rmmbpop a1i ccnfld ctopn cfv ctop wcel
      ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid
      ax-mp eleqtrrdi wph 1cnd dvmptconst wph cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cc cc0 csn cdif vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif cc cc0 csn cdif wss wph rmmbpss a1i sselda wph vx cv cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa 1cnd wph vx cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif cc cc cr cc cpr wcel wph cnelprrecn
      a1i wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif ccnfld ctopn cfv
      ccnfld ctopn cfv cc crest co cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif ccnfld ctopn cfv wcel wph rmmbpop a1i ccnfld ctopn cfv ctop wcel
      ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid
      ax-mp eleqtrrdi dvmptidg dvmptdiv wph cF rmmbpg.1 rmmbpg.2 rmmbpdf0
      dvmptcmul dvmptsub $.
  $( The derivative is defined throughout the punctured disk. $)
  rmmbghd $p |- ( ph -> ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) C_ dom (
    CC _D ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( F ` x )
    - ( F ` 0 ) ) / ( x ^ 2 ) ) ) ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif cc vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cmpt cdv
      co cdm cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif ssid wph cc vx cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin
      co vx cv c2 cexp co cdiv co cmpt cdv co cdm vx cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif vx cv cc cF cdv co cfv cc0 cmin co vx cv c2 cexp co
      cmul co c1 vx cv cmul co c1 vx cv cmul co caddc co vx cv cF cfv cc0 cF
      cfv cmin co cmul co cmin co vx cv c2 cexp co c2 cexp co cdiv co cmpt cdm
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wph cc vx cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2
      cexp co cdiv co cmpt cdv co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vx cv cc cF cdv co cfv cc0 cmin co vx cv c2 cexp co cmul co c1 vx
      cv cmul co c1 vx cv cmul co caddc co vx cv cF cfv cc0 cF cfv cmin co
      cmul co cmin co vx cv c2 cexp co c2 cexp co cdiv co cmpt wph vx cF
      rmmbpg.1 rmmbpg.2 rmmbgdv dmeqd wph vx vx cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif vx cv cc cF cdv co cfv cc0 cmin co vx cv c2 cexp co cmul
      co c1 vx cv cmul co c1 vx cv cmul co caddc co vx cv cF cfv cc0 cF cfv
      cmin co cmul co cmin co vx cv c2 cexp co c2 cexp co cdiv co cmpt cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cc cF cdv co cfv cc0 cmin
      co vx cv c2 cexp co cmul co c1 vx cv cmul co c1 vx cv cmul co caddc co
      vx cv cF cfv cc0 cF cfv cmin co cmul co cmin co vx cv c2 cexp co c2 cexp
      co cdiv co cvv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cc
      cF cdv co cfv cc0 cmin co vx cv c2 cexp co cmul co c1 vx cv cmul co c1
      vx cv cmul co caddc co vx cv cF cfv cc0 cF cfv cmin co cmul co cmin co
      vx cv c2 cexp co c2 cexp co cdiv co cmpt eqid vx cv cc cF cdv co cfv cc0
      cmin co vx cv c2 cexp co cmul co c1 vx cv cmul co c1 vx cv cmul co caddc
      co vx cv cF cfv cc0 cF cfv cmin co cmul co cmin co vx cv c2 cexp co c2
      cexp co cdiv co cvv wcel wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif wcel wa vx cv cc cF cdv co cfv cc0 cmin co vx cv c2 cexp co
      cmul co c1 vx cv cmul co c1 vx cv cmul co caddc co vx cv cF cfv cc0 cF
      cfv cmin co cmul co cmin co vx cv c2 cexp co c2 cexp co cdiv ovex a1i
      dmmptd eqtrd sseqtrrid $.
  $( The derivative is defined throughout the punctured disk. $)
  rmmbwhd $p |- ( ph -> ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) C_ dom (
    CC _D ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( F ` x
    ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x. ( 1 / x ) ) ) ) )
    ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif cc vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF
      cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cdv co cdm cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif ssid wph cc vx cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co
      cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cdv
      co cdm vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cc cF cdv
      co cfv cc0 cmin co vx cv c2 cexp co cmul co c1 vx cv cmul co c1 vx cv
      cmul co caddc co vx cv cF cfv cc0 cF cfv cmin co cmul co cmin co vx cv
      c2 cexp co c2 cexp co cdiv co cc0 cc cF cdv co cfv cc0 vx cv cmul co c1
      c1 cmul co cmin co vx cv c2 cexp co cdiv co cmul co cmin co cmpt cdm cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif wph cc vx cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2
      cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co
      cmpt cdv co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cc cF
      cdv co cfv cc0 cmin co vx cv c2 cexp co cmul co c1 vx cv cmul co c1 vx
      cv cmul co caddc co vx cv cF cfv cc0 cF cfv cmin co cmul co cmin co vx
      cv c2 cexp co c2 cexp co cdiv co cc0 cc cF cdv co cfv cc0 vx cv cmul co
      c1 c1 cmul co cmin co vx cv c2 cexp co cdiv co cmul co cmin co cmpt wph
      vx cF rmmbpg.1 rmmbpg.2 rmmbwdv dmeqd wph vx vx cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif vx cv cc cF cdv co cfv cc0 cmin co vx cv c2 cexp
      co cmul co c1 vx cv cmul co c1 vx cv cmul co caddc co vx cv cF cfv cc0
      cF cfv cmin co cmul co cmin co vx cv c2 cexp co c2 cexp co cdiv co cc0
      cc cF cdv co cfv cc0 vx cv cmul co c1 c1 cmul co cmin co vx cv c2 cexp
      co cdiv co cmul co cmin co cmpt cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vx cv cc cF cdv co cfv cc0 cmin co vx cv c2 cexp co cmul co c1 vx
      cv cmul co c1 vx cv cmul co caddc co vx cv cF cfv cc0 cF cfv cmin co
      cmul co cmin co vx cv c2 cexp co c2 cexp co cdiv co cc0 cc cF cdv co cfv
      cc0 vx cv cmul co c1 c1 cmul co cmin co vx cv c2 cexp co cdiv co cmul co
      cmin co cvv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cc cF
      cdv co cfv cc0 cmin co vx cv c2 cexp co cmul co c1 vx cv cmul co c1 vx
      cv cmul co caddc co vx cv cF cfv cc0 cF cfv cmin co cmul co cmin co vx
      cv c2 cexp co c2 cexp co cdiv co cc0 cc cF cdv co cfv cc0 vx cv cmul co
      c1 c1 cmul co cmin co vx cv c2 cexp co cdiv co cmul co cmin co cmpt eqid
      vx cv cc cF cdv co cfv cc0 cmin co vx cv c2 cexp co cmul co c1 vx cv
      cmul co c1 vx cv cmul co caddc co vx cv cF cfv cc0 cF cfv cmin co cmul
      co cmin co vx cv c2 cexp co c2 cexp co cdiv co cc0 cc cF cdv co cfv cc0
      vx cv cmul co c1 c1 cmul co cmin co vx cv c2 cexp co cdiv co cmul co
      cmin co cvv wcel wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      wcel wa vx cv cc cF cdv co cfv cc0 cmin co vx cv c2 cexp co cmul co c1
      vx cv cmul co c1 vx cv cmul co caddc co vx cv cF cfv cc0 cF cfv cmin co
      cmul co cmin co vx cv c2 cexp co c2 cexp co cdiv co cc0 cc cF cdv co cfv
      cc0 vx cv cmul co c1 c1 cmul co cmin co vx cv c2 cexp co cdiv co cmul co
      cmin ovex a1i dmmptd eqtrd sseqtrrid $.
$}

${
  $d x F $.
  rmmbpfin.1 $e |- ( ph -> F : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> CC ) $.
  rmmbpfin.2 $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D F )
    ) $.
  $( Holomorphicity on the punctured disk. $)
  rmmbghol $p |- ( ph -> ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) C_ dom (
    CC _D ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( F ` x )
    - ( F ` 0 ) ) / ( x ^ 2 ) ) ) ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl
      cfv co cc cF cdv co cdm wss cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif cc vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv
      cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cmpt cdv co cdm wss
      rmmbpfin.1 rmmbpfin.2 cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1
      cabs cmin ccom cbl cfv co cc cF cdv co cdm wss wa vx cF cc0 c1 cabs cmin
      ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co
      cdm wss simpl cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin
      ccom cbl cfv co cc cF cdv co cdm wss simpr rmmbghd syl2anc $.
  $( Continuity on the punctured disk. $)
  rmmbgcn $p |- ( ph -> ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |->
    ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) ) e. ( ( ( 0 ( ball ` ( abs o. -
    ) ) 1 ) \ { 0 } ) -cn-> CC ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc vx cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2
      cexp co cdiv co cmpt wph vx cF rmmbpfin.1 rmmbpfin.2 rmmbgf wph vx cF
      rmmbpfin.1 rmmbpfin.2 rmmbghol rmancn $.
  $( Holomorphicity on the punctured disk. $)
  rmmbwhol $p |- ( ph -> ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) C_ dom (
    CC _D ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( F ` x
    ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x. ( 1 / x ) ) ) ) )
    ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl
      cfv co cc cF cdv co cdm wss cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif cc vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv
      cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx
      cv cdiv co cmul co cmin co cmpt cdv co cdm wss rmmbpfin.1 rmmbpfin.2 cc0
      c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co
      cc cF cdv co cdm wss wa vx cF cc0 c1 cabs cmin ccom cbl cfv co cc cF wf
      cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss simpl cc0 c1 cabs
      cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv
      co cdm wss simpr rmmbwhd syl2anc $.
  $( Continuity on the punctured disk. $)
  rmmbwcn $p |- ( ph -> ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |->
    ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x. ( 1
    / x ) ) ) ) e. ( ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) -cn-> CC ) )
    $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc vx cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2
      cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co
      cmpt wph vx cF rmmbpfin.1 rmmbpfin.2 rmmbwf wph vx cF rmmbpfin.1
      rmmbpfin.2 rmmbwhol rmancn $.
$}
