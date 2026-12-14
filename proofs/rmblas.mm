${
  rmblrot.1 $e |- ( ph -> C e. CC ) $.
  rmblrot.2 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmblrot.3 $e |- ( ph -> Z e. CC ) $.
  $( Multiplication by a unit complex number preserves modulus. $)
  rmblrot $p |- ( ph -> ( abs ` ( C x. Z ) ) = ( abs ` Z ) ) $=
    wph cC cZ cmul co cabs cfv cC cabs cfv cZ cabs cfv cmul co c1 cZ cabs cfv
      cmul co cZ cabs cfv wph cC cZ rmblrot.1 rmblrot.3 absmuld wph cC cabs
      cfv c1 cZ cabs cfv cmul rmblrot.2 oveq1d wph cZ cabs cfv wph cZ cabs cfv
      wph cZ rmblrot.3 abscld recnd mullidd 3eqtrd $.
$}

${
  rmblrtlt.1 $e |- ( ph -> C e. CC ) $.
  rmblrtlt.2 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmblrtlt.3 $e |- ( ph -> Z e. CC ) $.
  rmblrtlt.4 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  $( Rotation preserves the open unit disk. $)
  rmblrtlt $p |- ( ph -> ( abs ` ( C x. Z ) ) < 1 ) $=
    wph cC cZ cmul co cabs cfv cZ cabs cfv c1 clt wph cC cZ rmblrtlt.1
      rmblrtlt.2 rmblrtlt.3 rmblrot rmblrtlt.4 eqbrtrd $.
$}

${
  rmblm.1 $e |- ( ph -> T e. RR ) $.
  rmblm.2 $e |- ( ph -> 0 <_ T ) $.
  rmblm.3 $e |- ( ph -> T < 1 ) $.
  rmblm.4 $e |- ( ph -> C e. CC ) $.
  rmblm.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmblm.6 $e |- ( ph -> Z e. CC ) $.
  rmblm.7 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  $( The nontrivial Blaschke factor is defined on the disk. $)
  rmblmcl $p |- ( ph -> ( ( T - ( C x. Z ) ) / ( 1 - ( T x. ( C x. Z ) ) ) )
    e. CC ) $=
    wph cT cC cZ cmul co rmblm.1 rmblm.2 rmblm.3 wph cC cZ rmblm.4 rmblm.6
      mulcld wph cC cZ rmblm.4 rmblm.5 rmblm.6 rmblm.7 rmblrtlt rmmbcl $.
  $( The modulus of the nontrivial factor is strictly less than one. $)
  rmblmlt $p |- ( ph -> ( abs ` ( ( T - ( C x. Z ) ) / ( 1 - ( T x. ( C x. Z )
    ) ) ) ) < 1 ) $=
    wph cT cC cZ cmul co rmblm.1 rmblm.2 rmblm.3 wph cC cZ rmblm.4 rmblm.6
      mulcld wph cC cZ rmblm.4 rmblm.5 rmblm.6 rmblm.7 rmblrtlt rmmob $.
  $( The degree-two correction is complex-valued. $)
  rmblcl $p |- ( ph -> ( Z x. ( ( T - ( C x. Z ) ) / ( 1 - ( T x. ( C x. Z ) )
    ) ) ) e. CC ) $=
    wph cZ cT cC cZ cmul co cmin co c1 cT cC cZ cmul co cmul co cmin co cdiv
      co rmblm.6 wph cC cT cZ rmblm.1 rmblm.2 rmblm.3 rmblm.4 rmblm.5 rmblm.6
      rmblm.7 rmblmcl mulcld $.
  $( The normalized quadratic Blaschke correction contracts the modulus.  C is
    the conjugate of the chosen direction. $)
  rmblas $p |- ( ph -> ( abs ` ( Z x. ( ( T - ( C x. Z ) ) / ( 1 - ( T x. ( C
    x. Z ) ) ) ) ) ) <_ ( abs ` Z ) ) $=
    wph cZ cT cC cZ cmul co cmin co c1 cT cC cZ cmul co cmul co cmin co cdiv
      co cmul co cabs cfv cZ cabs cfv cT cC cZ cmul co cmin co c1 cT cC cZ
      cmul co cmul co cmin co cdiv co cabs cfv cmul co cZ cabs cfv cle wph cZ
      cT cC cZ cmul co cmin co c1 cT cC cZ cmul co cmul co cmin co cdiv co
      rmblm.6 wph cC cT cZ rmblm.1 rmblm.2 rmblm.3 rmblm.4 rmblm.5 rmblm.6
      rmblm.7 rmblmcl absmuld wph cZ cabs cfv cT cC cZ cmul co cmin co c1 cT
      cC cZ cmul co cmul co cmin co cdiv co cabs cfv cmul co cZ cabs cfv c1
      cmul co cZ cabs cfv cle wph cT cC cZ cmul co cmin co c1 cT cC cZ cmul co
      cmul co cmin co cdiv co cabs cfv c1 cZ cabs cfv wph cT cC cZ cmul co
      cmin co c1 cT cC cZ cmul co cmul co cmin co cdiv co wph cC cT cZ rmblm.1
      rmblm.2 rmblm.3 rmblm.4 rmblm.5 rmblm.6 rmblm.7 rmblmcl abscld wph 1red
      wph cZ rmblm.6 abscld wph cZ rmblm.6 absge0d wph cT cC cZ cmul co cmin
      co c1 cT cC cZ cmul co cmul co cmin co cdiv co cabs cfv c1 wph cT cC cZ
      cmul co cmin co c1 cT cC cZ cmul co cmul co cmin co cdiv co wph cC cT cZ
      rmblm.1 rmblm.2 rmblm.3 rmblm.4 rmblm.5 rmblm.6 rmblm.7 rmblmcl abscld
      wph 1red wph cC cT cZ rmblm.1 rmblm.2 rmblm.3 rmblm.4 rmblm.5 rmblm.6
      rmblm.7 rmblmlt ltled lemul2ad wph cZ cabs cfv wph cZ cabs cfv wph cZ
      rmblm.6 abscld recnd mulridd breqtrd eqbrtrd $.
  $( The open unit disk maps into itself. $)
  rmbldisk $p |- ( ph -> ( abs ` ( Z x. ( ( T - ( C x. Z ) ) / ( 1 - ( T x. (
    C x. Z ) ) ) ) ) ) < 1 ) $=
    wph cZ cT cC cZ cmul co cmin co c1 cT cC cZ cmul co cmul co cmin co cdiv
      co cmul co cabs cfv cZ cabs cfv c1 wph cZ cT cC cZ cmul co cmin co c1 cT
      cC cZ cmul co cmul co cmin co cdiv co cmul co wph cC cT cZ rmblm.1
      rmblm.2 rmblm.3 rmblm.4 rmblm.5 rmblm.6 rmblm.7 rmblcl abscld wph cZ
      rmblm.6 abscld wph 1red wph cC cT cZ rmblm.1 rmblm.2 rmblm.3 rmblm.4
      rmblm.5 rmblm.6 rmblm.7 rmblas rmblm.7 lelttrd $.
  rmblstr.nz $e |- ( ph -> Z =/= 0 ) $.
  $( At every nonzero point of the disk the radial inequality is strict. $)
  rmblstr $p |- ( ph -> ( abs ` ( Z x. ( ( T - ( C x. Z ) ) / ( 1 - ( T x. ( C
    x. Z ) ) ) ) ) ) < ( abs ` Z ) ) $=
    wph cZ cT cC cZ cmul co cmin co c1 cT cC cZ cmul co cmul co cmin co cdiv
      co cmul co cabs cfv cZ cabs cfv cT cC cZ cmul co cmin co c1 cT cC cZ
      cmul co cmul co cmin co cdiv co cabs cfv cmul co cZ cabs cfv clt wph cZ
      cT cC cZ cmul co cmin co c1 cT cC cZ cmul co cmul co cmin co cdiv co
      rmblm.6 wph cC cT cZ rmblm.1 rmblm.2 rmblm.3 rmblm.4 rmblm.5 rmblm.6
      rmblm.7 rmblmcl absmuld wph cZ cabs cfv cT cC cZ cmul co cmin co c1 cT
      cC cZ cmul co cmul co cmin co cdiv co cabs cfv cmul co cZ cabs cfv c1
      cmul co cZ cabs cfv clt wph cT cC cZ cmul co cmin co c1 cT cC cZ cmul co
      cmul co cmin co cdiv co cabs cfv c1 cZ cabs cfv wph cT cC cZ cmul co
      cmin co c1 cT cC cZ cmul co cmul co cmin co cdiv co wph cC cT cZ rmblm.1
      rmblm.2 rmblm.3 rmblm.4 rmblm.5 rmblm.6 rmblm.7 rmblmcl abscld wph 1red
      wph cZ rmblm.6 rmblstr.nz absrpcld wph cC cT cZ rmblm.1 rmblm.2 rmblm.3
      rmblm.4 rmblm.5 rmblm.6 rmblm.7 rmblmlt ltmul2dd wph cZ cabs cfv wph cZ
      cabs cfv wph cZ rmblm.6 abscld recnd mulridd breqtrd eqbrtrd $.
$}

${
  rmbl0.1 $e |- ( ph -> T e. RR ) $.
  rmbl0.2 $e |- ( ph -> 0 <_ T ) $.
  rmbl0.3 $e |- ( ph -> T < 1 ) $.
  rmbl0.4 $e |- ( ph -> C e. CC ) $.
  rmbl0.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  $( The Blaschke correction fixes the origin. $)
  rmbl0 $p |- ( ph -> ( 0 x. ( ( T - ( C x. 0 ) ) / ( 1 - ( T x. ( C x. 0 ) )
    ) ) ) = 0 ) $=
    wph cT cC cc0 cmul co cmin co c1 cT cC cc0 cmul co cmul co cmin co cdiv co
      wph cC cT cc0 rmbl0.1 rmbl0.2 rmbl0.3 rmbl0.4 rmbl0.5 wph 0cnd cc0 cabs
      cfv c1 clt wbr wph cc0 cabs cfv cc0 c1 clt abs0 0lt1 eqbrtri a1i rmblmcl
      mul02d $.
$}
