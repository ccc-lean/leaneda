module loop_acc_tb;
  logic clk = 0;
  logic rst;
  logic rst_t;
  logic [8-1:0] x;
  logic [1-1:0] done;
  logic [8-1:0] acc_out;
  logic [8-1:0] t_x;
  logic [1-1:0] t_e_done;
  logic [8-1:0] t_e_acc_out;
  leaneda_examples_loop_acc dut (.clk(clk), .rst(rst), .x(x), .done(done), .acc_out(acc_out));
  always #5 clk = ~clk;
  integer tb_fd;
  integer tb_code;
  integer tb_k;
  integer tb_errs;
  logic tb_ok;
  initial begin
    tb_fd = $fopen("loop_acc.vectors", "r");
    if (tb_fd == 0) begin $display("VECTORS FAIL: cannot open vectors"); $finish; end
    tb_k = 0; tb_errs = 0; rst = 1; 
    while (!$feof(tb_fd)) begin
      @(negedge clk);
      tb_code = $fscanf(tb_fd, "%h %h %h %h", rst_t, t_x, t_e_done, t_e_acc_out);
      if (tb_code == 4) begin
    rst = rst_t;
    x = t_x;
      #1;
      tb_ok = (tb_k >= 1);
          if (tb_ok && done !== t_e_done) begin $display("MISMATCH done k=%0d got=%h exp=%h", tb_k, done, t_e_done); tb_errs = tb_errs + 1; end
          if (tb_ok && acc_out !== t_e_acc_out) begin $display("MISMATCH acc_out k=%0d got=%h exp=%h", tb_k, acc_out, t_e_acc_out); tb_errs = tb_errs + 1; end
      tb_k = tb_k + 1;
      end
    end
    if (tb_errs == 0) $display("VECTORS PASS %0d cycles", tb_k);
    else $display("VECTORS FAIL %0d mismatches", tb_errs);
    $finish;
  end
endmodule
