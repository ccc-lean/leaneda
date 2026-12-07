module leaneda_examples_alu8 (
    input  var logic         clk,
    input  var logic         rst,
    input  var logic [2-1:0] op ,
    input  var logic [8-1:0] a  ,
    input  var logic [8-1:0] b  ,
    output var logic [8-1:0] y  
);

    always_comb begin
        if ((op == 2'd0)) begin
            y = (a + b);
        end else begin
            if ((op == 2'd1)) begin
                y = (a - b);
            end else begin
                if ((op == 2'd2)) begin
                    y = (a & b);
                end else begin
                    y = (a | b);
                end
            end
        end
    end
endmodule
//# sourceMappingURL=alu8.sv.map
