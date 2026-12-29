
\NeedsTeXFormat{LaTeX2e}
\ProvidesClass{ieja}[2006/03/18 IEJA Class]

\LoadClass[reqno]{amsart}

\paperheight 297mm\paperwidth 210mm

\addtolength{\topmargin}{-0.1cm}%14mm}
\addtolength{\topmargin}{-26pt}
\addtolength{\oddsidemargin}{-5mm}
\addtolength{\evensidemargin}{-5mm}

\textheight 200mm
\textwidth=30pc

\headheight=36pt \headsep=7mm
\footskip=12pt
\topskip=10pt
\columnsep=10pt \columnseprule=0pt
\marginparwidth=90pt
\marginparsep=11pt
\marginparpush=5pt

\let\xshipout\shipout

%\def\shipout{\futurelet\SomeBox\yshipout} (sayfanin koselerine isaret koyuyor.)

\def\yshipout
    {\ifx\SomeBox\box        \let\next\shipAfterRegister
     \else \ifx\SomeBox\copy \let\next\shipAfterRegister
     \else                   \let\next\shipAfterBox \fi\fi
     \afterassignment\next\setbox0=
     }
\def\shipAfterBox{\aftergroup\shipAfterRegister}

\newdimen\croplength \croplength=5mm
\newdimen\cropsep \cropsep=1mm
\newdimen\cropwidth \cropwidth=0.2pt

\def\crophrule{\vrule height\cropwidth depth0pt width\croplength}
\def\cropvrule{\vrule width\cropwidth depth0pt height\croplength}

\def\shipAfterRegister
    {\setbox0\vbox
        {\offinterlineskip
         \dimen0\cropsep\advance\dimen0\croplength
         \setbox2\hbox to \wd0
                {

\kern-10mm
\kern-.5\cropwidth
                 \cropvrule

                 \hskip17.5cm
                 \cropvrule
                 \kern-.5\cropwidth
%Not used?
\kern0mm
}
         \setbox4\hbox to \wd0{\llap{\crophrule\kern\cropsep
%Amount extra to move left horizontal rule to the left
\kern10mm
}
%Distance between left  and right horizontal rule
\hskip17.45cm

                               \rlap{
%Amount extra to move rigft horizontal rule to the right
\kern-10mm
\kern\cropsep\crophrule}}
%Move whole page down by this amount
\kern5mm
         \kern-\dimen0
         \copy2
         \kern\cropsep\kern-.5\cropwidth
         \copy4
         \kern-.5\cropwidth
         % padding
         \kern0mm
         % the box to be shipped
%first Move whole page back by this amount
\kern-5mm
         \box0
% padding from bottom of text to lower marks
\kern10mm
         % and now the top in reverse
         \kern-.5\cropwidth
         \box4
         \kern-.5\cropwidth\kern\cropsep
         \box2
     }
  \xshipout\box0
\relax}



%%%%%%%%%%%%%
%Top of the page stuff

\def\serieslogo@{\vtop to -8pt{%
   \parindent\z@
{
\fontsize{7.5}{8\p@}\selectfont
\parbox[b]{0.6\textwidth}{{%\footnotesize 
      \textsc {International Electronic Journal of Algebra}}\newline
%     \scriptsize
\textsc{Volume} \currentvolume\ (\currentyear) \pagerange\endgraf\vss}}}
}
\def\ISSN{1306-6048}
\def\currentvolume{00}
\def\currentyear{20xx}
\def\pagerange{xx--yy}

%%%%%%%%%%%%%%%


%%%%%%%%%%%%%
%Footnote Stuff
\def\footnoterule{\kern-.4\p@
         \hrule\@width 12pc\kern11\p@\kern-\footnotesep}


\long\def\@footnotetext#1{\insert\footins{%
   \normalfont\footnotesize
   \interlinepenalty\interfootnotelinepenalty
   \splittopskip\footnotesep \splitmaxdepth \dp\strutbox
   \floatingpenalty\@MM \hsize\columnwidth
   \@parboxrestore \parindent\z@ \sloppy
   \edef\@currentlabel{\p@footnote\@thefnmark}%
   \@makefntext{\rule\z@\footnotesep\ignorespaces#1\unskip\strut\par}}}

\renewcommand{\subjclassname}{{\bf Mathematics Subject Classification \textup{(2020)}}:}
%\textsc{AMS Mathematics Subject Classification: }}

\def\@setsubjclass{%
   {\itshape\subjclassname}\enspace\@subjclass\@addpunct.}


\def\@setkeywords{%
%   {\itshape
{ \keywordsname :}\bf \textsc \enspace \@keywords\@addpunct.}



%%%%%%%%%%%%%%%%%%%%%%%%
% First Page style

\def\ps@firstpage{\ps@plain
   \def\@oddfoot{\normalfont\scriptsize \hfil     \hfil
      \global\topskip\normaltopskip}%
   \let\@evenfoot\@oddfoot
   \def\@oddhead{\serieslogo@\hss}%
   \let\@evenhead\@oddhead}%


%%%%%%%%%%%%%%%%%%%%



%%%%%%%%%%%%%%%%%%%
%Title stuff

\def\@setdate{\centering\footnotesize\@date}


\def\@setauthors{%
   \begingroup
   \trivlist
   \centering\normalsize \@topsep30\p@\relax
   \advance\@topsep by -\baselineskip
   \item\relax
   \andify\authors
%\uppercasenonmath\authors
%\textsc 
 \authors
   \endtrivlist
   \endgroup
}

\def\maketitle{\par
   \@topnum\z@ % this prevents figures from falling at the top of page 1
%  \@setcopyright
   \uppercasenonmath\shorttitle
   \ifx\@empty\shortauthors \let\shortauthors\shorttitle
   \else \andify\shortauthors \uppercasenonmath\shortauthors \fi
   \begingroup
   \@maketitle
   \toks@\@xp{\shortauthors}\@temptokena\@xp{\shorttitle}%
   \edef\@tempa{\@nx\markboth{\the\toks@}{\the\@temptokena}}\@tempa
   \endgroup
\thispagestyle{firstpage}% this sets first page specifications
   \c@footnote\z@
   \def\do##1{\let##1\relax}%
   \do\maketitle \do\@maketitle \do\title \do\@xtitle \do \@title
   \do\author \do\@xauthor \do\address \do\@xaddress
   \do\email \do\@xemail \do\curraddr \do\@xcurraddr
\do\commby \do\@commby
   \do\dedicatory \do\@dedicatory \do\thanks \do\thankses
   \do\keywords \do\@keywords \do\subjclass \do\@subjclass
}
\def\@maketitle{%
   \normalfont\normalsize
   \let\@makefnmark\relax  \let\@thefnmark\relax
   \ifx\@empty\@subjclass\else \@footnotetext{\@setsubjclass}\fi
   \ifx\@empty\@keywords\else \@footnotetext{\@setkeywords}\fi
   \ifx\@empty\thankses\else \@footnotetext{%
     \def\par{\let\par\@par}\@setthanks}\fi
   \@mkboth{\@nx\shortauthors}{\@nx\shorttitle}%
   \global\topskip30\p@\relax % 5.5pc   "   "   "     "     "
   \@settitle
   \ifx\@empty\authors \else \@setauthors \fi
   \ifx\@empty\@date\else \@setdate \fi
\ifx\@empty\@dedicatory
   \else
     \baselineskip18\p@
     \vtop{\centering{\footnotesize\itshape\@dedicatory\@@par}%
       \global\dimen@i\prevdepth}\prevdepth\dimen@i
   \fi
   \@setabstract
   \normalsize
   \if@titlepage
     \newpage
   \else
     \dimen@34\p@ \advance\dimen@-\baselineskip
     \vskip\dimen@\relax
   \fi
}

%%%%%%%%%%%%%%%%%%%%%%%%%%%%
%Other Page Styles



   \def\@evenhead{
       \rlap{\normalsize \thepage}\hfil
\normalfont\scriptsize\leftmark{}{}\hfil}%
   \def\@oddhead{\normalfont\scriptsize \hfil
       \rightmark{}{}\hfil \llap{\normalsize\thepage}}%
   \let\@mkboth\markboth


%%%%%%%%%%%%%%%%%%%%%%%%%%%
%Address Stuff

\def\@setaddresses{\par
   \nobreak \begingroup
\footnotesize
   \def\author##1{\nobreak\addvspace\bigskipamount}%
   \def\\{\newline \ignorespaces}%
   \interlinepenalty\@M
   \def\address##1##2{\begingroup
     \par\addvspace\bigskipamount\noindent
     \@ifnotempty{##1}{\ignorespaces##1\unskip}%
     {\rmfamily\newline\ignorespaces##2}\par\endgroup}%
   \def\curraddr##1##2{\begingroup
     \@ifnotempty{##2}{\nobreak\noindent{\itshape Current address}%
       \@ifnotempty{##1}{, \ignorespaces##1\unskip}\/:\space
       ##2\par\endgroup}}%
   \def\email##1##2{\begingroup
     \@ifnotempty{##2}{\nobreak  \noindent %{\itshape E-mail address}%
      %  \@ifnotempty{##1}{, \ignorespaces##1\unskip}\/:\space
       \rmfamily##2\par\endgroup}}%
   \addresses
   \endgroup
}

%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
%Section headings and stuff


\def\@sect#1#2#3#4#5#6[#7]#8{%
   \edef\@toclevel{\ifnum#2=\@m 0\else\number#2\fi}%
   \ifnum #2>\c@secnumdepth \let\@secnumber\@empty
   \else \@xp\let\@xp\@secnumber\csname the#1\endcsname\fi
  \ifnum #2>\c@secnumdepth
    \let\@svsec\@empty
  \else
     \refstepcounter{#1}%
     \edef\@svsec{\ifnum#2<\@m
        \@ifundefined{#1name}{}{%
          \ignorespaces\csname #1name\endcsname\space}\fi
        \@nx\textup{%
       \@nx\bfseries
          \csname the#1\endcsname.}\enspace
     }%
   \fi
   \@tempskipa #5\relax
   \ifdim \@tempskipa>\z@ % then this is not a run-in section heading
     \begingroup #6\relax
     \@hangfrom{\hskip #3\relax\@svsec}{\interlinepenalty\@M #8\par}%
     \endgroup
     \ifnum#2>\@m \else \@tocwrite{#1}{#8}\fi
   \else
   \def\@svsechd{#6\hskip #3\@svsec
     \@ifnotempty{#8}{\ignorespaces#8\unskip
        \@addpunct.}%
     \ifnum#2>\@m \else \@tocwrite{#1}{#8}\fi
   }%
   \fi
   \global\@nobreaktrue
   \@xsect{#5}}










\def\section{\@startsection{section}{1}%
   \z@{.7\linespacing\@plus\linespacing}{.5\linespacing}%
   {\bfseries\raggedright}}


%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
%Abstract

%\renewenvironment{abstract}{
% \newenvironment{Abstract}{
%  \ifx\maketitle\relax 
%     \ClassWarning{\@classname}{Abstract should precede
%       \protect\maketitle\space in AMS documentclasses; reported}%
%   \fi
%\global\setbox\abstractbox=\vtop \bgroup
%   \normalfont\footnotesize
%   \list{}{\labelwidth\z@\leftmargin3pc 
%\rightmargin\leftmargin\labelsep.5em}\item[\hskip\labelsep
%     {\abstractname}.]\ignorespaces
%}{
%   \endtrivlist
%   \egroup
%   \ifx\@setabstract\relax \@setabstracta \fi
%}



\renewenvironment{proof}[1][\proofname]{\par
   \normalfont
   \topsep6\p@\@plus6\p@ \trivlist
   \item[\hskip\labelsep\itshape
     #1\@addpunct{\bf .}]\ignorespaces
}{%
   \qed\endtrivlist
}

\renewcommand{\proofname}{{\normalfont\bfseries Proof}} %\sc Proof}}



%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
%Bibliography

\renewenvironment{thebibliography}[1]{%
   \@xp\section\@xp*\@xp{\centerline{\refname}}%
   \normalfont
%\footnotesize
\normalsize
\labelsep .5em\relax
   \renewcommand\theenumiv{\arabic{enumiv}}\let\p@enumiv\@empty
   \list{\@biblabel{\theenumiv}}{\settowidth\labelwidth{\@biblabel{#1}}%
     \leftmargin\labelwidth \advance\leftmargin\labelsep
     \usecounter{enumiv}}%
   \sloppy \clubpenalty\@M \widowpenalty\clubpenalty
   \sfcode`\.=\@m
}{%
   \def\@noitemerr{\@latex@warning{Empty `thebibliography' environment}}%

   \endlist
}

%%%%%%%%%%%%%%%%%%%%%%%
%Citation font

%\def\@cite#1#2{{%
%   \m@th\upshape\mdseries[{{\bfseries #1}\if@tempswa, #2\fi}]}}
%\@ifundefined{cite }{%
%   \expandafter\let\csname cite \endcsname\cite
%   \edef\cite{\@nx\protect\@xp\@nx\csname cite \endcsname}%
%}{}


\newif\if@cghi
\def\cite{\@cghitrue\@ifnextchar [{\@tempswatrue\@citex}{\@tempswafalse\@citex[]}}
\def\@citex[#1]#2{%
  \let\@citea\@empty
  \@cite{\@for\@citeb:=#2\do
    {\@citea\def\@citea{,\penalty\@m}%
     \edef\@citeb{\expandafter\@firstofone\@citeb}%
     \if@filesw\immediate\write\@auxout{\string\citation{\@citeb}}\fi
     \@ifundefined{b@\@citeb}{\mbox{\reset@font\bfseries ?}%
       \G@refundefinedtrue\@latex@warning
       {Citation `\@citeb' on page \thepage \space undefined}}%
     {\hbox{\csname b@\@citeb\endcsname}}}}{#1}}



\endinput
